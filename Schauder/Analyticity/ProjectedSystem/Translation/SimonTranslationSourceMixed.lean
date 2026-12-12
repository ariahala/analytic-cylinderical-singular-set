import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMoment
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxGeometry

/-! # Mixed estimates for the intrinsic translation-current remainder -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- Only the values on the precompact chart cells enter the link moment. -/
theorem simonTranslationTaylorMoment_congr
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : AnnularChartCover A) (v : P → NormalSection Γ) (hk : k = l+1)
    (j : Fin (n+1)) (w : Vec d) {Z Z' : Fin D.count → Vec l → SimonAreaFirstJet P n d l}
    (h : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) → Z i x = Z' i x) :
    simonTranslationTaylorMoment D v hk j w Z = simonTranslationTaylorMoment D v hk j w Z' := by
  apply integral_congr_ae
  filter_upwards with θ
  obtain ⟨i,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
  have hθ : A.param (D.index i) x = θ := he
  rw [← hθ, simonPrecompactAngularFunction_param D _ hx, simonPrecompactAngularFunction_param D _ hx,
    h i x (simonPrecompactAngularCell_subset_closedBall D i hx)]

/-- Mixed-norm bounds for the paired translation Taylor current on compatible
triples with smooth angular representatives. -/
def HasMixedTranslationTaylorMomentEstimate (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l+1)
    (j : Fin (n+1)) (w : Vec d) : Prop :=
    ∃ K ≥ 0, ∃ δ > 0, ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0), (B : ℝ) < δ →
      ∀ (zH : Bool → Point n → LinkSobolev A s) (z₀ : Bool → Point n → Vec d) (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U : Bool → Point n → LinkTensorSobolev A 1 s)
      (M : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Bool → Point n → LinkTensorSobolev A 2 s) (Q : Bool → Point n → LinkSobolev A (s+2))
      (G : Bool → Point n → Fin (n+1) → LinkSobolev A (s+1))
      (hX : ∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U b) (M b) (H b) ≤ (B : ℝ≥0∞))
      (hΔ : cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U true - U false) (M true - M false) (H true - H false) ≤ (Δ : ℝ≥0∞))
      (h₀ : ∀ b, DifferentiableOn ℝ (z₀ b) (cylinder n R))
      (h₁ : ∀ b, DifferentiableOn ℝ (z₁ b) (cylinder n R))
      (hq : ∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R))
      (hQ : ∀ b, ∀ p ∈ cylinder n R,
        lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q b p) = p.1⁻¹ • zH b p)
      (hH : ∀ b, ∀ p ∈ cylinder n R, H b p = linkTensorDerivativeCLM A hsphere 2 s (Q b p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) (zH b) p))
      (hG : ∀ b, ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G b p j) =
        rCylGradient (fun y => y.1⁻¹ • zH b y) p j)
      (hM : ∀ b, ∀ p ∈ cylinder n R, ∀ j, M b p j = linkTensorDerivativeCLM A hsphere 1 s (G b p j))
      (χ : Bool → Point n → SmoothNormalSection A)
      (g : Bool → Point n → Fin (n+1) → SmoothNormalSection A)
      (hχ : ∀ b p, p ∈ cylinder n R → Q b p = smoothLinkSobolev A hsphere (s+2) (χ b p))
      (hg : ∀ b p, p ∈ cylinder n R → ∀ a, G b p a = smoothLinkSobolev A hsphere (s+1) (g b p a)),
      let low (b : Bool) (p : Point n) := (z₁ b p, fderiv ℝ (z₀ b) p, p.1 • fderiv ℝ (z₁ b) p)
      let moment (b : Bool) (p : Point n) := simonTranslationTaylorMoment D v hk j w
        (fun i x => simonAngularFluxTripleJet (low b p) (χ b p) (g b p) (D.index i) x)
      cylHolder α R (moment true) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
      cylHolder α R (fun p => moment true p - moment false p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ))

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- For arbitrary compatible triples the translation current, after subtraction of
its constant and linear parts, has quadratic size and a two-input difference
bound in the manuscript's mixed seminorm, uniformly in the cylinder radius.
The smooth angular representatives identify the integrands on the link. -/
theorem exists_mixedBounds_translationTaylorMoment (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l+1)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) (j : Fin (n+1)) (w : Vec d)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l → H^{((s+1 : ℕ) : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    HasMixedTranslationTaylorMomentEstimate D hsphere s v hk j w := by
  classical
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let e := Module.finBasis ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨M₀,C,hC,t,ht,_,_,_,hValue,hBound⟩ := exists_simonTranslationTaylorMoment_estimate
    D v hk hm ξ j w hr F hF hEval
  obtain ⟨L,hL,hInput⟩ := D.exists_mixedBounds_angularFluxInputs hsphere hs e hm
  refine ⟨C * L^2,mul_nonneg hC (sq_nonneg _),t / L,div_pos ht hL,?_⟩
  intro α R B Δ hsmall zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM χ g hχ hg low moment
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let u (b : Bool) (p : Point n) := T (low b p,Q b p,G b p)
  have hLB := mul_nonneg hL.le B.2
  have hRange : L * (B : ℝ) < t := (mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp hsmall)
  obtain ⟨hu,hd⟩ := hInput α R B Δ zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM
  obtain ⟨hsize,hdiff⟩ := hBound α R (L * B) (L * Δ) (u true) (u false)
    hLB hRange (mul_nonneg hL.le Δ.2) (hu true) (hu false) hd
  have heq (b : Bool) (p : Point n) (hp : p ∈ cylinder n R) : M₀ (u b p) = moment b p := by
    let jet i x := simonAngularFluxTripleJet (low b p) (χ b p) (g b p) (D.index i) x
    have hCoords (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) (a) :
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u b p i a) =
          (simonFluxJetCoordinates e (jet i x) a : ℂ) := by
      change chartBesselPointEvalL hm _ x (T (low b p,Q b p,G b p) i a) = _
      rw [hχ b p hp, show G b p = fun a => smoothLinkSobolev A hsphere (s+1) (g b p a) from funext (hg b p hp)]
      exact D.angularFluxInputCLM_eval_triple hsphere e hm (low b p) (χ b p) (g b p) i hx a
    have hReal (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) (a) :
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u b p i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u b p i a) := by
      rw [hCoords i x hx a,Complex.ofReal_re]
    refine (hValue (u b p) ((norm_le_of_tripleHolder hp hLB (hu b)).trans_lt hRange) hReal).trans ?_
    refine simonTranslationTaylorMoment_congr D v hk j w (fun i x hx => ?_)
    change chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (u b p i) x = jet i x
    simp only [chartBesselRealJet, hCoords i x hx, Complex.ofReal_re, hξ]
  constructor
  · exact (cylHolder_congr α R (fun p hp => (heq true p hp).symm)).trans_le
      (hsize.trans_eq (by congr 1; ring))
  · exact (cylHolder_congr α R (fun p hp => congrArg₂ (· - ·) (heq true p hp).symm
      (heq false p hp).symm)).trans_le (hdiff.trans_eq (by congr 1; ring))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
/-- The normalized minimal-link family itself supplies the chart lifts. On a
single cover all paired translation currents have the mixed estimates. -/
theorem exists_normalizedFamily_mixedBounds_translationTaylorMoment
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1)
    (hint : DegreeOneIntegrable A k) (hs : 2 ≤ s)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C β) (ρ : ℝ) (D : AnnularChartCover A),
      let v := fun b => holderHeightSection C (V b)
      0 < ρ ∧ v 0 = 0 ∧
      (∀ b ∈ ball 0 ρ, holderHeightDegreeOneL C hβ₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
      (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧
        O ⊆ chart.domain ∧ O ⊆ ball 0 ρ ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
      ∀ (j : Fin (n+1)) (w : Vec d), HasMixedTranslationTaylorMomentEstimate D hsphere s v hk j w := by
  intro E
  obtain ⟨V,ρ,D,r,F,hρ,hv,hMin,hAgree,hr,hF,hEval⟩ :=
    exists_normalizedFamily_closedCoreAreaCovectors C hsphere hk hmin hβ hβ₁ hint (s+1) n hm
  exact ⟨V,ρ,D,hρ,hv,hMin,hAgree,fun j w =>
    exists_mixedBounds_translationTaylorMoment D hsphere hs _ hk hm j w hr F hF hEval⟩

end
end Schauder.Analyticity
