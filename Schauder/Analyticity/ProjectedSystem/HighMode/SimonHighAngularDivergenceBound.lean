import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointRealization
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

/-! # Quadratic estimate for the chart angular divergence -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped BesselPotentialSpace ENNReal LineDeriv NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private def besselOrderCongr {r t : ℝ} (h : r = t) :
    H^{r}(Vec l) ≃L[ℝ] H^{t}(Vec l) := by
  subst t
  exact ContinuousLinearEquiv.refl ℝ _

private theorem besselOrderCongr_pointEval {r t : ℝ} (h : r = t)
    (hr : finrank ℝ (Vec l) < 2 * r) (ht : finrank ℝ (Vec l) < 2 * t)
    (hr₀ : 0 ≤ r) (ht₀ : 0 ≤ t) (x : Vec l) (f : H^{r}(Vec l)) :
    chartBesselPointEvalL ht ht₀ x (besselOrderCongr h f) = chartBesselPointEvalL hr hr₀ x f := by
  subst t
  rfl

private def angularFluxDerivativeOrder (s : ℕ) {l : ℕ} :
    H^{((s + 1 : ℕ) : ℝ)}(Vec l) ≃L[ℝ] H^{(s : ℝ) + 1}(Vec l) :=
  besselOrderCongr (Nat.cast_add_one s)

/-- Take the angular divergence of every ambient component of the metric-weighted
flux on every chart, losing one Bessel potential derivative. -/
def AnnularChartCover.angularFluxDivergenceArrayCLM (D : AnnularChartCover A) (s : ℕ) :
    SimonFluxChartOutputs D (s + 1) →L[ℝ] (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun b =>
    (chartBesselDivergenceCLM (s := (s : ℝ)) (fun a : Fin l => EuclideanSpace.single a 1)).comp
      (ContinuousLinearMap.pi fun a => ((angularFluxDerivativeOrder s).toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (a, b))).comp (ContinuousLinearMap.proj i))

/-- Classical flux representatives on an open set give the classical divergence
of the same representatives there. -/
theorem AnnularChartCover.angularFluxDivergenceArrayCLM_eval_of_eq_on (D : AnnularChartCover A)
    (hs : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ))
    (f : SimonFluxChartOutputs D (s + 1)) (i : Fin D.count)
    (F : Fin l → Fin d → Vec l → ℝ) {O : Set (Vec l)} (hO : IsOpen O) {x : Vec l} (hx : x ∈ O)
    (hf : ∀ a b y, y ∈ O → (chartBesselPointEvalL hm (Nat.cast_nonneg (s + 1)) y (f i (a, b))).re =
      F a b y) (b : Fin d) :
    (chartBesselPointEvalL hs (Nat.cast_nonneg s) x (D.angularFluxDivergenceArrayCLM s f i b)).re =
      ∑ a : Fin l, lineDeriv ℝ (F a b) x (EuclideanSpace.single a 1) := by
  have hm' : finrank ℝ (Vec l) < 2 * ((s : ℝ) + 1) := by simpa only [Nat.cast_add_one] using hm
  have h₁ : 0 ≤ (s : ℝ) + 1 := by positivity
  let g (b : Fin d) (a : Fin l) := angularFluxDerivativeOrder s (f i (a, b))
  have hg (b : Fin d) (a : Fin l) (y : Vec l) (hy : y ∈ O) :
      (chartBesselPointEvalL hm' h₁ y (g b a)).re = F a b y := by
    rw [show g b a = besselOrderCongr (Nat.cast_add_one s) (f i (a, b)) from rfl,
      besselOrderCongr_pointEval _ hm hm' (Nat.cast_nonneg (s + 1)) h₁]
    exact hf a b y hy
  change angularFluxDivergenceVector hs (Nat.cast_nonneg s) g x b = _
  exact angularFluxDivergenceVector_apply_eq_lineDeriv hs (Nat.cast_nonneg s) hm' h₁
    g (fun b a => F a b) hO hx hg b

/-- The pointwise model-subtracted angular flux for a triple with smooth angular
representatives of the divided height and its radius-weighted base derivative. -/
def simonAngularFluxTripleRemainder (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hk : k = l + 1) (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d)
    (χ : SmoothNormalSection A) (w : Fin (n + 1) → SmoothNormalSection A) (i : Fin A.count)
    (a : Fin l) (b : Fin d) (x : Vec l) : ℝ :=
  let j := simonAngularFluxTripleJet g χ w i x
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  simonAngularFluxComponent A i x (J j - J 0 - fderiv ℝ J 0 j) a b

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- The angular divergence of the Taylor remainder of the area flux has a
radius-uniform quadratic cylinder Hölder bound in chart `H^s`. For smooth
admissible lifts the estimated array evaluates to the classical angular
divergence on each open chart core. -/
theorem SimonAngularFluxEstimate.exists_mixedBound_angularDivergence_for_triples
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l + 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hsEval : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ a, simonFluxJetCoordinates e z a • ξ a = z)
    (F : SimonAngularFluxEstimate D v hk hm ξ) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ (α : ℝ≥0) (R : ℝ) (B : ℝ≥0), (B : ℝ) < δ →
      ∀ (zH : Point n → LinkSobolev A s) (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
        (U : Point n → LinkTensorSobolev A 1 s)
        (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s) (Q : Point n → LinkSobolev A (s + 2))
        (G : Point n → Fin (n + 1) → LinkSobolev A (s + 1)),
        cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞) →
        ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R) →
        (∀ p ∈ cylinder n R,
          lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • zH p) →
        (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) →
        (∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s + 1 by omega) (G p j) =
          rCylGradient (fun y => y.1⁻¹ • zH y) p j) →
        (∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j)) →
        let low (p : Point n) := (z₁ p, fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p)
        let u (p : Point n) := D.angularFluxInputCLM hsphere k n s e hm (low p, Q p, G p)
        let W (p : Point n) := D.angularFluxDivergenceArrayCLM s (F.remainder (u p))
        cylHolder α R W ≤ ENNReal.ofReal (K * (B : ℝ) ^ 2) ∧
        ∀ p ∈ cylinder n R, ∀ χ : SmoothNormalSection A, ∀ w : Fin (n + 1) → SmoothNormalSection A,
          Q p = smoothLinkSobolev A hsphere (s + 2) χ →
          (∀ j, G p j = smoothLinkSobolev A hsphere (s + 1) (w j)) →
          ∀ i b x, x ∈ ball (D.center i) (D.radius i) →
          (chartBesselPointEvalL hsEval (Nat.cast_nonneg s) x (W p i b)).re =
            ∑ a : Fin l, lineDeriv ℝ
              (simonAngularFluxTripleRemainder v hk (low p) χ w (D.index i) a b) x
              (EuclideanSpace.single a 1) := by
  let T := D.angularFluxDivergenceArrayCLM s
  obtain ⟨K, hK, δ, hδ, hF⟩ := F.exists_mixedBounds_for_triples D hsphere hs v hk e hm ξ hξ
  refine ⟨‖T‖ * K, mul_nonneg T.opNorm_nonneg hK, δ, hδ, ?_⟩
  intro α R B hB zH z₀ z₁ U M H Q G hX hq hQ hH hG hM low u W
  obtain ⟨_, _, _, hRem, hPoint⟩ := hF α R B hB zH z₀ z₁ U M H Q G hX hq hQ hH hG hM
  constructor
  · refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R (fun p => F.remainder (u p))).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul T.opNorm_nonneg, ofReal_norm]
    exact mul_le_mul_right hRem _
  · intro p hp χ w hχ hw i b x hx
    apply D.angularFluxDivergenceArrayCLM_eval_of_eq_on hsEval hm (F.remainder (u p)) i _ isOpen_ball hx
      _ b
    intro a b y hy
    exact (hPoint p hp χ w hχ hw i a b y (ball_subset_closedBall hy)).2

end
end Schauder.Analyticity
