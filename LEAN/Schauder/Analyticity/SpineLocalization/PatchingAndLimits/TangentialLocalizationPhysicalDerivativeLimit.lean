import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationDerivativeLimit
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotJets
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms
import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

/-! Passing tangential quotients and their physical base jets to the axial derivative. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENat ENNReal NNReal Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def derivativeCoordinates (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Point n →L[ℝ] E) →L[ℝ] PiLp 2 (fun _ : Fin (n + 1) => E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ E (coordDir n j))

private theorem derivativeCoordinates_fderiv (u : Point n → E) :
    derivativeCoordinates n E ∘ fderiv ℝ u = cylGradient u := rfl

private theorem contDiffOn_cylGradient_one {R : ℝ} {u : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n R)) : ContDiffOn ℝ 1 (cylGradient u) (cylinder n R) := by
  rw [← derivativeCoordinates_fderiv]
  exact (derivativeCoordinates n E).contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_ball) (by norm_num))

private theorem weightedHessian_eq_radial_cylGradient {u : Point n → E} {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) : weightedHessian u p = p.1 • cylGradient (cylGradient u) p := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let P : PiLp 2 (fun _ : Fin (n + 1) => E) →L[ℝ] E := PiLp.proj 2 _ j
  have hP : P ∘ cylGradient u = dirDeriv (coordDir n j) u := rfl
  have hG : DifferentiableAt ℝ (cylGradient u) p := by
    rw [← derivativeCoordinates_fderiv]
    exact (derivativeCoordinates n E).differentiableAt.comp p
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  change p.1 • fderiv ℝ (dirDeriv (coordDir n j) u) p (coordDir n i) =
    p.1 • P (fderiv ℝ (cylGradient u) p (coordDir n i))
  rw [← hP, P.fderiv_comp_left hG, ContinuousLinearMap.comp_apply]

private theorem tendsto_tangentialDiffQuot_of_differentiableAt (v : Vec n) {p : Point n}
    {u : Point n → E} (hu : DifferentiableAt ℝ u p) :
    Tendsto (fun t => tangentialDiffQuot t v u p) (𝓝[≠] (0 : ℝ)) (𝓝 (dirDeriv (0, v) u p)) := by
  let P : ℝ →L[ℝ] Point n := (ContinuousLinearMap.id ℝ ℝ).smulRight (0, v)
  have hP : HasDerivAt (fun t : ℝ => p + t • (0, v)) (0, v) 0 := by
    have h := P.hasFDerivAt (x := (0 : ℝ))
    simpa only [P, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, one_smul]
      using h.hasDerivAt.const_add p
  have h := (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP (by simp)).tendsto_slope_zero
  have hEq : (fun t => tangentialDiffQuot t v u p) =
      fun t : ℝ => t⁻¹ • ((u ∘ (fun a : ℝ => p + a • (0, v))) (0 + t) -
        (u ∘ (fun a : ℝ => p + a • (0, v))) 0) := by
    funext t
    have hShift : spineRescale (t • v) 1 p = p + t • ((0, v) : Point n) := by
      apply Prod.ext
      · simp [spineRescale]
      · simp [spineRescale, add_comm]
    simp only [tangentialDiffQuot, Function.comp_apply, zero_add, zero_smul, add_zero, hShift]
  rw [hEq]
  exact h

private theorem tendstoUniformlyOn_of_pointwise_and_modulus {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {D : Set X} (hD : IsCompact D)
    {u : ℕ → X → Y} {g : X → Y} (hPoint : ∀ x ∈ D, Tendsto (fun i => u i x) atTop (𝓝 (g x)))
    (hMod : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ i x y, x ∈ D → y ∈ D → dist x y < δ → dist (u i x) (u i y) ≤ ε) :
    TendstoUniformlyOn u g atTop D := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hMod (ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := hD.elim_finite_subcover (fun q : D => ball (q : X) δ) (fun _ => isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
  have hFar : ∀ᶠ i in atTop, ∀ q ∈ K, dist (u i q) (g q) < ε / 4 := by
    apply (eventually_all_finset K).mpr
    intro q hq
    have hOpen : ball (g (q : X)) (ε / 4) ∈ 𝓝 (g (q : X)) := ball_mem_nhds _ (by positivity)
    exact (hPoint q q.property) hOpen
  filter_upwards [hFar] with i hi
  intro x hx
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hK hx)
  obtain ⟨hqK, hqx⟩ := mem_iUnion.mp hq
  have hNear : dist x q < δ := mem_ball.mp hqx
  have hLim : dist (g x) (g q) ≤ ε / 4 := by
    apply le_of_tendsto ((hPoint x hx).dist (hPoint q q.property))
    exact Eventually.of_forall fun j => hMod j x q hx q.property hNear
  have h₁ := dist_triangle (g x) (g q) (u i x)
  have h₂ := dist_triangle (g q) (u i q) (u i x)
  rw [dist_comm (g q) (u i q), dist_comm (u i q) (u i x)] at h₂
  have h₃ := hMod i x q hx q.property hNear
  linarith only [h₁, h₂, hLim, hi q hqK, h₃, hε]

/-- The signed quotient converges in value at every point where the original
field is differentiable. -/
theorem tendsto_tangentialDiffQuot_sequence_at (v : Vec n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) {u : Point n → E} {p : Point n}
    (hu : DifferentiableAt ℝ u p) :
    Tendsto (fun j => tangentialDiffQuot (t j) v u p) atTop (𝓝 (dirDeriv (0, v) u p)) :=
  (tendsto_tangentialDiffQuot_of_differentiableAt v hu).comp ht

private theorem jointDist_le_two_norm_sub (x y : Point n) : jointDist x y ≤ 2 * ‖x - y‖ := by
  have h₁ : |x.1 - y.1| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (x - y)
  have h₂ : ‖x.2 - y.2‖ ≤ ‖x - y‖ := by
    simpa only [Prod.snd_sub] using norm_snd_le (x - y)
  simpa only [jointDist, two_mul] using add_le_add h₁ h₂

private theorem local_holder_of_weighted_cylHolder {R : ℝ} {a : ℕ} {u : ℕ → Point n → E}
    {α B : ℝ≥0} (hα : α ≤ 1) (hB : ∀ i, cylHolder α R (fun p => p.1 ^ a • u i p) ≤ (B : ℝ≥0∞))
    {p : Point n} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (hD : closedBall p δ ⊆ cylinder n R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x y, x ∈ closedBall p δ → y ∈ closedBall p δ →
      ‖u i x - u i y‖ ≤ C * ‖x - y‖ ^ (α : ℝ) := by
  let D := closedBall p δ
  let b (q : Point n) := (q.1 ^ a)⁻¹
  let f (i : ℕ) (q : Point n) := q.1 ^ a • u i q
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hb : ContDiffOn ℝ 1 b (cylinder n R) :=
    (contDiffOn_inv ℝ).comp ((contDiff_fst.pow a).contDiffOn)
      (fun q hq => pow_ne_zero a hq.1.1.ne')
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn (hb.continuousOn.mono hD)
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn
    ((hb.fderiv_of_isOpen hOpen (m := 0) (by norm_num)).continuousOn.mono hD)
  have hpD : p ∈ D := mem_closedBall_self hδ.le
  have hC₀₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ p hpD)
  have hC₁₀ : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ p hpD)
  let C := C₀ * (B : ℝ) * (2 : ℝ) ^ (α : ℝ) + C₁ * (B : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro i x y hx hy
  have hfd : ∀ q ∈ D, DifferentiableAt ℝ b q := fun q hq =>
    (hb.contDiffAt (hOpen.mem_nhds (hD hq))).differentiableAt one_ne_zero
  have hLip := (convex_closedBall p δ).norm_image_sub_le_of_norm_fderiv_le hfd hC₁ hy hx
  have hNorm : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    have h := dist_triangle x p y
    rw [dist_comm p y] at h
    linarith only [hx', hy', hδ₁, h]
  have hExp : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have hPow : ‖x - y‖ ≤ ‖x - y‖ ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x - y)) hNorm α.coe_nonneg hExp
  have hSup : cylSup R (f i) ≤ (B : ℝ≥0∞) := le_self_add.trans (hB i)
  have hfy : ‖f i y‖ ≤ (B : ℝ) :=
    (norm_le_toReal_cylSup (hSup.trans_lt ENNReal.coe_lt_top) (hD hy)).trans
      (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hSup)
  have hSub : ‖f i x - f i y‖ ≤ (B : ℝ) * (2 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine (norm_sub_le_cylHolder_mul_on ((hB i).trans_lt ENNReal.coe_lt_top) (hD hx) (hD hy)).trans ?_
    apply mul_le_mul ?_ (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
      (jointDist_le_two_norm_sub x y) α.coe_nonneg) (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _) B.coe_nonneg
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hB i)
  have hInv (q : Point n) (hq : q ∈ D) : b q • f i q = u i q := by
    rw [show b q • f i q = (q.1 ^ a)⁻¹ • (q.1 ^ a • u i q) from rfl, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (hD hq).1.1.ne'), one_smul]
  rw [← hInv x hx, ← hInv y hy]
  have he : b x • f i x - b y • f i y = b x • (f i x - f i y) + (b x - b y) • f i y := by
    rw [smul_sub, sub_smul]
    abel
  rw [he]
  change _ ≤ (C₀ * (B : ℝ) * (2 : ℝ) ^ (α : ℝ) + C₁ * (B : ℝ)) * ‖x - y‖ ^ (α : ℝ)
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    calc
      _ ≤ C₀ * ((B : ℝ) * (2 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
        mul_le_mul (hC₀ x hx) hSub (norm_nonneg _) hC₀₀
      _ = _ := by ring
  · rw [norm_smul]
    calc
      _ ≤ (C₁ * ‖x - y‖ ^ (α : ℝ)) * (B : ℝ) :=
        mul_le_mul (hLip.trans (mul_le_mul_of_nonneg_left hPow hC₁₀)) hfy (norm_nonneg _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- A common physical Hölder bound on the weighted first and second jets of
signed quotients makes their axial derivative twice continuously differentiable
in the interior, and the two physical base jets converge pointwise. -/
theorem contDiffOn_axialDerivative_of_quotient_jet_bounds [CompleteSpace E]
    (v : Vec n) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) {R S : ℝ}
    (hfit : ∀ j, ‖t j • v‖ + R ≤ S) {u : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n S)) (hRS : R ≤ S)
    (α B : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) (a : ℕ)
    (hG : ∀ j, cylHolder α R (fun p => p.1 ^ a • cylGradient (tangentialDiffQuot (t j) v u) p) ≤ (B : ℝ≥0∞))
    (hJ : ∀ j, cylHolder α R (fun p => p.1 ^ a • weightedHessian (tangentialDiffQuot (t j) v u) p) ≤ (B : ℝ≥0∞)) :
    ContDiffOn ℝ 2 (dirDeriv (0, v) u) (cylinder n R) ∧
      (∀ p ∈ cylinder n R, Tendsto (fun j => cylGradient (tangentialDiffQuot (t j) v u) p) atTop
        (𝓝 (cylGradient (dirDeriv (0, v) u) p))) ∧
      (∀ p ∈ cylinder n R, Tendsto (fun j => weightedHessian (tangentialDiffQuot (t j) v u) p) atTop
        (𝓝 (weightedHessian (dirDeriv (0, v) u) p))) := by
  let w := dirDeriv ((0, v) : Point n) u
  let f (j : ℕ) := tangentialDiffQuot (t j) v u
  let g (j : ℕ) := cylGradient (f j)
  let g₀ := dirDeriv ((0, v) : Point n) (cylGradient u)
  let H (j : ℕ) := weightedHessian (f j)
  let D (j : ℕ) := fderiv ℝ (g j)
  let G := PiLp 2 (fun _ : Fin (n + 1) => E)
  let A := gradientToFDeriv n G
  let P := gradientToFDeriv n E
  let J := derivativeCoordinates n G
  have hOpenR : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hOpenS : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (ball_subset_ball hRS)
  have hf (j : ℕ) : ContDiffOn ℝ 2 (f j) (cylinder n R) := contDiffOn_tangentialDiffQuot (t j) v (hfit j) hu
  have hGC (j : ℕ) : ContDiffOn ℝ 1 (g j) (cylinder n R) := contDiffOn_cylGradient_one (hf j)
  have hF (x : Point n) (hx : x ∈ cylinder n R) : Tendsto (fun j => f j x) atTop (𝓝 (w x)) :=
    tendsto_tangentialDiffQuot_sequence_at v ht
      ((hu.contDiffAt (hOpenS.mem_nhds (hSub hx))).differentiableAt (by norm_num))
  have hGpoint (x : Point n) (hx : x ∈ cylinder n R) : Tendsto (fun j => g j x) atTop (𝓝 (g₀ x)) := by
    have he (j : ℕ) : g j x = tangentialDiffQuot (t j) v (cylGradient u) x := by
      have hx' := mapsTo_spineRescale_cylinder (t j • v) zero_lt_one (by simpa only [one_mul] using hfit j) hx
      exact cylGradient_tangentialDiffQuot (t j) v
        ((hu.contDiffAt (hOpenS.mem_nhds (hSub hx))).of_le (by norm_num))
        ((hu.contDiffAt (hOpenS.mem_nhds hx')).of_le (by norm_num))
    simp only [he]
    exact tendsto_tangentialDiffQuot_sequence_at v ht
      (((contDiffOn_cylGradient_one hu).contDiffAt (hOpenS.mem_nhds (hSub hx))).differentiableAt one_ne_zero)
  have hLocal (p : Point n) (hp : p ∈ cylinder n R) : ContDiffAt ℝ 2 w p ∧
      Tendsto (fun j => g j p) atTop (𝓝 (cylGradient w p)) ∧
      Tendsto (fun j => H j p) atTop (𝓝 (weightedHessian w p)) := by
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hOpenR.mem_nhds hp)
    let δ := min (r / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    have hCB : closedBall p δ ⊆ cylinder n R := fun x hx =>
      hBall (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))))
    have hB : ball p δ ⊆ cylinder n R := ball_subset_closedBall.trans hCB
    obtain ⟨C, hC, hGhold⟩ := local_holder_of_weighted_cylHolder hα₁ hG hδ hδle hCB
    obtain ⟨C', hC', hJhold⟩ := local_holder_of_weighted_cylHolder (a := a + 1) (u := fun j x => J (D j x))
      hα₁ (by
        intro j
        refine (le_of_eq ?_).trans (hJ j)
        apply cylHolder_congr
        intro x hx
        change x.1 ^ (a + 1) • J (D j x) = x.1 ^ a • H j x
        rw [pow_succ, mul_smul]
        exact congrArg (fun y => x.1 ^ a • y)
          (weightedHessian_eq_radial_cylGradient ((hf j).contDiffAt (hOpenR.mem_nhds hx))).symm) hδ hδle hCB
    have hDhold (j : ℕ) (x : Point n) (hx : x ∈ ball p δ) (y : Point n) (hy : y ∈ ball p δ) :
        ‖D j y - D j x‖ ≤ (‖A‖ * C') * ‖y - x‖ ^ (α : ℝ) := by
      have he (q : Point n) : A (J (D j q)) = D j q := gradientToFDeriv_cylGradient (g j) q
      rw [← he y, ← he x, ← map_sub, mul_assoc]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (hJhold j y x (ball_subset_closedBall hy) (ball_subset_closedBall hx)) (norm_nonneg _))
    have hGU : TendstoUniformlyOn g g₀ atTop (closedBall p δ) := by
      apply tendstoUniformlyOn_of_pointwise_and_modulus (isCompact_closedBall p δ)
        (fun x hx => hGpoint x (hCB hx))
      intro ε hε
      have hExp : 0 < (α : ℝ) := by exact_mod_cast hα
      have hCont : ContinuousAt (fun b : ℝ => C * b ^ (α : ℝ)) 0 :=
        continuous_const.continuousAt.mul (Real.continuousAt_rpow_const 0 α (Or.inr hExp.le))
      have hSmall : ∀ᶠ b in 𝓝 (0 : ℝ), C * b ^ (α : ℝ) < ε :=
        hCont.tendsto.eventually_lt_const (by simpa only [Real.zero_rpow hExp.ne', mul_zero] using hε)
      obtain ⟨η, hη, hηε⟩ := Metric.mem_nhds_iff.mp hSmall
      refine ⟨η, hη, fun j x y hx hy hxy => ?_⟩
      have hb : dist x y ∈ ball (0 : ℝ) η := by
        simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hxy
      rw [dist_eq_norm]
      refine (hGhold j x y hx hy).trans (le_of_lt ?_)
      rw [← dist_eq_norm]
      exact hηε hb
    have hGU' := hGU.mono ball_subset_closedBall
    have hDU : ∃ L : Point n → Point n →L[ℝ] G,
        TendstoUniformlyOn D L atTop (ball p (δ / 2)) ∧ ∀ x ∈ ball p (δ / 2), HasFDerivAt g₀ (L x) x :=
      exists_tendstoUniformlyOn_derivative_of_uniform_holder (M := ‖A‖ * C')
        (by linarith only [hδ] : δ / 2 < δ) (by exact_mod_cast hα) (mul_nonneg (norm_nonneg A) hC') hGU'
        (fun j x hx => ((hGC j).contDiffAt (hOpenR.mem_nhds (hB hx))).differentiableAt one_ne_zero |>.hasFDerivAt)
        hDhold
    obtain ⟨L, hLU, hL⟩ := hDU
    have hSmall : ball p (δ / 2) ⊆ ball p δ := ball_subset_ball (by linarith only [hδ])
    have hLC : ContinuousOn L (ball p (δ / 2)) := hLU.continuousOn ((Eventually.of_forall fun j =>
      ((hGC j).fderiv_of_isOpen hOpenR (m := 0) (by norm_num)).continuousOn.mono (hSmall.trans hB)).frequently)
    have hdf (x : Point n) (hx : x ∈ ball p δ) : HasFDerivAt w (P (g₀ x)) x :=
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (P.uniformContinuous.comp_tendstoUniformlyOn hGU')
        (fun j y hy => by
          change HasFDerivAt (f j) (P (cylGradient (f j) y)) y
          rw [gradientToFDeriv_cylGradient]
          exact ((hf j).contDiffAt (hOpenR.mem_nhds (hB hy))).differentiableAt (by norm_num) |>.hasFDerivAt)
        (fun y hy => hF y (hB hy)) hx
    have hgw (x : Point n) (hx : x ∈ ball p δ) : g₀ x = cylGradient w x := by
      apply PiLp.ext
      intro i
      change g₀ x i = fderiv ℝ w x (coordDir n i)
      have hEq := congrArg (fun L : Point n →L[ℝ] E => L (coordDir n i)) (hdf x hx).fderiv
      change fderiv ℝ w x (coordDir n i) = P (g₀ x) (coordDir n i) at hEq
      rw [gradientToFDeriv_apply] at hEq
      cases i using Fin.cases with
      | zero => simpa [coordDir, radialDir] using hEq.symm
      | succ i => simpa [coordDir, tangentDir, PiLp.single_apply] using hEq.symm
    have hGC₀ : ContDiffOn ℝ 1 g₀ (ball p (δ / 2)) := by
      refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 0)).mpr ⟨?_, by norm_num, ?_⟩
      · exact fun x hx => (hL x hx).differentiableAt.differentiableWithinAt
      · exact contDiffOn_zero.mpr (hLC.congr fun x hx => (hL x hx).fderiv)
    have hW : ContDiffOn ℝ 2 w (ball p (δ / 2)) := by
      refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 1)).mpr ⟨?_, by norm_num, ?_⟩
      · exact fun x hx => (hdf x (hSmall hx)).differentiableAt.differentiableWithinAt
      · exact (P.contDiff.comp_contDiffOn hGC₀).congr fun x hx => (hdf x (hSmall hx)).fderiv
    have hpSmall : p ∈ ball p (δ / 2) := mem_ball_self (half_pos hδ)
    have hw : ContDiffAt ℝ 2 w p := hW.contDiffAt (isOpen_ball.mem_nhds hpSmall)
    refine ⟨hw, (hgw p (hSmall hpSmall)) ▸ hGpoint p hp, ?_⟩
    have hEqNear : g₀ =ᶠ[𝓝 p] cylGradient w := by
      filter_upwards [isOpen_ball.mem_nhds (hSmall hpSmall)] with x hx
      exact hgw x hx
    have hEq : L p = fderiv ℝ (cylGradient w) p := (hL p hpSmall).fderiv.symm.trans hEqNear.fderiv_eq
    have hJet := (J.continuous.continuousAt.tendsto.comp (hLU.tendsto_at hpSmall)).const_smul p.1
    have he (j : ℕ) : H j p = p.1 • J (D j p) :=
      weightedHessian_eq_radial_cylGradient ((hf j).contDiffAt (hOpenR.mem_nhds hp))
    have hew : weightedHessian w p = p.1 • J (L p) := by
      rw [hEq]
      exact weightedHessian_eq_radial_cylGradient hw
    simp only [he, hew]
    exact hJet
  exact ⟨fun p hp => (hLocal p hp).1.contDiffWithinAt, fun p hp => (hLocal p hp).2.1,
    fun p hp => (hLocal p hp).2.2⟩

end Schauder.Analyticity
