import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMoment
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxFlat

/-! # Weighted divergence of the integrated translation Taylor current -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The weighted divergence of currents with vanishing first jets has quadratic
size and a two-input difference bound in the joint norm of the current input
and its weighted derivatives. -/
theorem exists_scaledEulerFlux_flat_cylHolder_le (m : ℕ) (M : Fin (n+1) → E → ℝ)
    (hM : ∀ j, ContDiffAt ℝ 3 (M j) 0) (h₀ : ∀ j, M j 0 = 0)
    (h₁ : ∀ j, fderiv ℝ (M j) 0 = 0) :
    let Q := simonScaledEulerFlux m M (fun _ => 0)
    ∃ K ≥ 0, ∃ δ > 0, ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ)
      (u z : Point N → E × (Fin (n+1) → E)),
      0 ≤ B → B < δ → 0 ≤ Δ →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
      cylHolder α R (fun p => Q (u p)) ≤ ENNReal.ofReal (K * B^2) ∧
      cylHolder α R (fun p => Q (u p) - Q (z p)) ≤ ENNReal.ofReal (K * B * Δ) :=
  exists_simonScaledEulerFlux_flat_cylHolder_le m M hM h₀ h₁

private theorem hasDerivAt_comp_affine_line (Q : E → ℝ) (u z : E) (hQ : DifferentiableAt ℝ Q u) :
    HasDerivAt (fun t : ℝ => Q (u+t • z)) (fderiv ℝ Q u z) 0 := by
  have hl : HasDerivAt (fun t : ℝ => u+t • z) z 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add u
  exact hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem eventually_affine_line_mem_ball (u z : E) {δ : ℝ} (hu : ‖u‖ < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, u + t • z ∈ ball 0 δ := by
  have h : ContinuousAt (fun t : ℝ => u + t • z) 0 := by fun_prop
  exact h (isOpen_ball.mem_nhds (by simpa only [zero_smul,add_zero,mem_ball_zero_iff] using hu))

variable {l d k m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
/-- All base components of the intrinsic Taylor current admit lifts on one
Sobolev chart array. The estimate uses the same angular order for the first
jet and its weighted base derivatives. The radius and constants are uniform
in the cylinder and the two fields. -/
theorem exists_simonTranslationDivergence_estimate (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (w : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    ∃ M : Fin (n+1) → SimonFluxChartInputs D ι m → ℝ, ∃ K ≥ 0, ∃ δ > 0,
      (∀ j, AnalyticOnNhd ℝ (M j) (ball 0 δ) ∧ M j 0 = 0 ∧ fderiv ℝ (M j) 0 = 0) ∧
      (∀ j u, ‖u‖ < δ →
        (∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
          ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
            chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) →
        M j u = simonTranslationTaylorMoment D v hk j w
          (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x)) ∧
      let Q := simonScaledEulerFlux (k-1) M (fun _ => 0)
      ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ)
        (u z : Point N → SimonFluxChartInputs D ι m × (Fin (n+1) → SimonFluxChartInputs D ι m)),
        0 ≤ B → B < δ → 0 ≤ Δ →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
        cylHolder α R (fun p => Q (u p)) ≤ ENNReal.ofReal (K * B^2) ∧
        cylHolder α R (fun p => Q (u p) - Q (z p)) ≤ ENNReal.ofReal (K * B * Δ) := by
  classical
  choose M C hC t ht ha h₀ h₁ hval _ using fun j : Fin (n+1) =>
    exists_simonTranslationTaylorMoment_estimate D v hk hm e j w hr F hF hEval
  obtain ⟨K,hK,η,hη,hEst⟩ := exists_scaledEulerFlux_flat_cylHolder_le (k-1) M
    (fun j => (ha j).contDiffAt) h₀ h₁
  have hNear : ∀ᶠ u in 𝓝 (0 : SimonFluxChartInputs D ι m), ∀ j,
      AnalyticAt ℝ (M j) u ∧ u ∈ ball 0 (t j) :=
    eventually_all.2 fun j => (ha j).eventually_analyticAt.and (ball_mem_nhds 0 (ht j))
  obtain ⟨ε,hε,hAll⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨M,K,hK,min ε η,lt_min hε hη,?_,?_,?_⟩
  · exact fun j => ⟨fun u hu => (hAll u (ball_subset_ball (min_le_left _ _) hu) j).1,h₀ j,h₁ j⟩
  · intro j u hu
    exact hval j u (mem_ball_zero_iff.mp
      (hAll u (mem_ball_zero_iff.mpr (hu.trans_le (min_le_left _ _))) j).2)
  · intro Q N α R B Δ u z hB hSmall
    exact hEst α R B Δ u z hB (hSmall.trans_le (min_le_right _ _))

/-- The directional derivative of an analytic lift is the derivative of the
intrinsic Taylor integral on the affine line of real Sobolev chart jets.
Only the center of that line has to lie in the small ball. -/
theorem hasDerivAt_translationTaylorMoment_chartLine (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (j : Fin (n+1)) (w : Vec d) {δ : ℝ}
    (M : SimonFluxChartInputs D ι m → ℝ)
    (u z : SimonFluxChartInputs D ι m) (hu : ‖u‖ < δ) (hM : DifferentiableAt ℝ M u)
    (hReal : ∀ y ∈ ({u,z} : Set (SimonFluxChartInputs D ι m)), ∀ i x,
      x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
      ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a)).re : ℂ) =
        chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a))
    (hValue : ∀ y, ‖y‖ < δ →
      (∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a)) →
      M y = simonTranslationTaylorMoment D v hk j w
        (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (y i) x)) :
    HasDerivAt (fun t : ℝ => simonTranslationTaylorMoment D v hk j w
      (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e ((u+t • z) i) x))
      (fderiv ℝ M u z) 0 := by
  let line (t : ℝ) := u + t • z
  have hNear := eventually_affine_line_mem_ball u z hu
  refine (hasDerivAt_comp_affine_line M u z hM).congr_of_eventuallyEq ?_
  filter_upwards [hNear] with t ht
  refine (hValue (line t) (mem_ball_zero_iff.mp ht) ?_).symm
  intro i x hx a
  let ev := (chartBesselPointEvalL hm (Nat.cast_nonneg m) x).restrictScalars ℝ
  have h₁ : ((ev (u i a)).re : ℂ) = ev (u i a) := hReal u (by simp) i x hx a
  have h₂ : ((ev (z i a)).re : ℂ) = ev (z i a) := hReal z (by simp) i x hx a
  change ((ev (u i a + t • z i a)).re : ℂ) = ev (u i a + t • z i a)
  have hs : ev (t • z i a) = t • ev (z i a) := ev.map_smul t (z i a)
  rw [ev.map_add,hs]
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_add,Complex.ofReal_mul,h₁,h₂]

/-- The normalized divergence in independent chart jets, expressed entirely
using the integrated translation Taylor current. Each derivative varies the
first jet in one radius-weighted base direction. -/
def simonTranslationTaylorChartDivergence (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (w : Vec d)
    (Z : SimonFluxChartInputs D ι m × (Fin (n+1) → SimonFluxChartInputs D ι m)) : ℝ :=
  let moment j (y : SimonFluxChartInputs D ι m) := simonTranslationTaylorMoment D v hk j w
    (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (y i) x)
  ((k-1 : ℕ) : ℝ) * moment 0 Z.1 +
    ∑ j, deriv (fun t : ℝ => moment j (Z.1 + t • Z.2 j)) 0

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
/-- Quadratic and two-input bounds for the intrinsic integrated Taylor
divergence itself on real chart arrays. -/
theorem exists_translationTaylorChartDivergence_cylHolder_le (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (w : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    let Q := simonTranslationTaylorChartDivergence D v hk hm e w
    ∃ K ≥ 0, ∃ δ > 0, ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ)
      (Z : Bool → Point N → SimonFluxChartInputs D ι m × (Fin (n+1) → SimonFluxChartInputs D ι m)),
      0 ≤ B → B < δ → 0 ≤ Δ →
      (∀ b, cylHolder α R (Z b) ≤ ENNReal.ofReal B) →
      cylHolder α R (fun p => Z true p - Z false p) ≤ ENNReal.ofReal Δ →
      (∀ b p, p ∈ cylinder N R → ∀ j, ∀ y ∈ ({(Z b p).1,(Z b p).2 j} : Set _),
        ∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (y i a)) →
      cylHolder α R (fun p => Q (Z true p)) ≤ ENNReal.ofReal (K * B^2) ∧
      cylHolder α R (fun p => Q (Z true p) - Q (Z false p)) ≤ ENNReal.ofReal (K * B * Δ) := by
  intro Q
  obtain ⟨M,K,hK,δ,hδ,hM,hValue,hEst⟩ :=
    exists_simonTranslationDivergence_estimate D v hk hm e w hr F hF hEval
  refine ⟨K,hK,δ,hδ,?_⟩
  intro N α R B Δ Z hB hSmall hΔ hZ hDiff hReal
  obtain ⟨hsize,hdiff⟩ := hEst α R B Δ (Z true) (Z false) hB hSmall hΔ (hZ true) (hZ false) hDiff
  have heq (b : Bool) (p : Point N) (hp : p ∈ cylinder N R) :
      Q (Z b p) = simonScaledEulerFlux (k-1) M (fun _ => 0) (Z b p) := by
    let u := (Z b p).1
    let z := (Z b p).2
    have hu : ‖u‖ < δ := by
      have h := (le_iSup (fun q : cylinder N R => ENNReal.ofReal ‖Z b q.val‖) ⟨p,hp⟩).trans
        ((le_self_add : cylSup R (Z b) ≤ cylHolder α R (Z b)).trans (hZ b))
      exact ((norm_fst_le (Z b p)).trans ((ENNReal.ofReal_le_ofReal_iff hB).mp h)).trans_lt hSmall
    let moment j (y : SimonFluxChartInputs D ι m) := simonTranslationTaylorMoment D v hk j w
      (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (y i) x)
    have h₀ : M 0 u = moment 0 u := hValue 0 u hu (hReal b p hp 0 u (by simp [u]))
    have hd j : deriv (fun t : ℝ => moment j (u + t • z j)) 0 = fderiv ℝ (M j) u (z j) :=
      (hasDerivAt_translationTaylorMoment_chartLine D v hk hm e j w (M j) u (z j) hu
        ((hM j).1 u (mem_ball_zero_iff.mpr hu)).differentiableAt (hReal b p hp j) (hValue j)).deriv
    change ((k-1 : ℕ) : ℝ) * moment 0 u + (∑ j, deriv (fun t : ℝ => moment j (u+t • z j)) 0) =
      ((k-1 : ℕ) : ℝ) • M 0 u + (∑ j, fderiv ℝ (M j) u (z j)) - 0
    simp only [← h₀,hd,sub_zero,smul_eq_mul]
  exact ⟨(cylHolder_congr α R (heq true)).trans_le hsize,
    (cylHolder_congr α R (fun p hp => congrArg₂ (· - ·) (heq true p hp) (heq false p hp))).trans_le hdiff⟩

/-- Along a differentiable chart field, a local identification of each
analytic current with its angular integral identifies the independent-jet
expression with the weighted divergence of those integrals. -/
theorem simonScaledEulerFlux_eq_weightedMomentDivergence
    (m : ℕ) (M : Fin (n+1) → E → ℝ) (u : Point n → E)
    (moment : Fin (n+1) → Point n → ℝ) {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hM : ∀ j, DifferentiableAt ℝ (M j) (u p))
    (hMoment : ∀ j, M j ∘ u =ᶠ[𝓝 p] moment j) :
    simonScaledEulerFlux m M (fun _ => 0)
      (u p, fun j => p.1 • dirDeriv (coordDir n j) u p) =
      (m : ℝ) * moment 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (moment j) p := by
  rw [simonScaledEulerFlux_eq_currentBalance m M (fun _ => 0) u hu hM, sub_zero]
  have h₀ : M 0 (u p) = moment 0 p := (hMoment 0).self_of_nhds
  have hder j : dirDeriv (coordDir n j) (M j ∘ u) p = dirDeriv (coordDir n j) (moment j) p :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hMoment j).fderiv_eq
  simp only [smul_eq_mul,h₀,hder]

end
end Schauder.Analyticity
