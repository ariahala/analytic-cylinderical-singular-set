import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationSourceDerivative

/-! # Strong axial derivatives from uniformly Hölder difference quotients -/

namespace Schauder.Analyticity

open Filter Metric MeasureTheory Set
open scoped ContDiff NNReal ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open private tendstoUniformlyOn_of_pointwise_and_modulus
  from Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit

/-- A sequence of Hölder-bounded difference quotients forces genuine differentiability.
The difference quotients of an antiderivative converge uniformly and have these quotients
as their first derivatives. -/
private theorem differentiableAt_of_quotient_holder {g : ℝ → E} (hg : Continuous g)
    {a α B M : ℝ} (ha : 0 < a) (hα : 0 < α) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (hSup : ∀ i x, x ∈ closedBall 0 a → ‖(t i)⁻¹ • (g (x + t i) - g x)‖ ≤ B)
    (hH : ∀ i x, x ∈ ball 0 a → ∀ y ∈ ball 0 a,
      ‖(t i)⁻¹ • (g (y + t i) - g y) - (t i)⁻¹ • (g (x + t i) - g x)‖ ≤
        M * ‖y - x‖ ^ α) : DifferentiableAt ℝ g 0 := by
  let F (x : ℝ) := ∫ z in (0 : ℝ)..x, g z
  let f (i : ℕ) (x : ℝ) := (t i)⁻¹ • (F (x + t i) - F x)
  let D (i : ℕ) (x : ℝ) := (t i)⁻¹ • (g (x + t i) - g x)
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable ..)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hf (i : ℕ) (x : ℝ) : HasDerivAt (f i) (D i x) x :=
    (((hF (x + t i)).comp_add_const x (t i)).sub (hF x)).const_smul _
  have hlim (x : ℝ) : Tendsto (fun i => f i x) atTop (𝓝 (g x)) :=
    (hF x).tendsto_slope_zero.comp ht
  have hU : TendstoUniformlyOn f g atTop (closedBall 0 a) := by
    apply tendstoUniformlyOn_of_pointwise_and_modulus (isCompact_closedBall ..) (fun x _ => hlim x)
    intro ε hε
    refine ⟨ε / (B + 1), div_pos hε (by positivity), ?_⟩
    intro i x y hx hy hxy
    have hb := (convex_closedBall (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hf i z).hasDerivWithinAt) (fun z hz => hSup i z hz) hy hx
    rw [dist_eq_norm] at hxy ⊢
    exact hb.trans ((mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) (norm_nonneg _)).trans
      (by simpa only [mul_comm] using ((lt_div_iff₀ (by positivity : 0 < B + 1)).mp hxy).le))
  let L (z : E) := ContinuousLinearMap.toSpanSingleton ℝ z
  have hSub (x y : E) : L y - L x = L (y - x) := by
    apply ContinuousLinearMap.ext
    intro b
    change b • y - b • x = b • (y - x)
    rw [smul_sub]
  obtain ⟨G, _, hG⟩ := exists_tendstoUniformlyOn_derivative_of_uniform_holder (r := a / 2)
    (by linarith : a / 2 < a) hα hM (hU.mono ball_subset_closedBall)
    (fun i x _ => (hf i x).hasFDerivAt)
    (fun i x hx y hy => by
      change ‖L (D i y) - L (D i x)‖ ≤ _
      rw [hSub]
      simpa only [L, ContinuousLinearMap.norm_toSpanSingleton] using hH i x hx y hy)
  exact (hG 0 (mem_ball_self (by positivity))).differentiableAt

/-- Uniform Hölder control of a null sequence of axial difference quotients gives a
strong axial derivative at every interior point, also for infinite-dimensional targets. -/
theorem differentiableAt_axialSlice_of_quotient_holder
    {n : ℕ} (v : Vec n) {R : ℝ} {u : Point n → E} (hu : ContinuousOn u (cylinder n R))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) {α B : ℝ≥0} (hα : 0 < α)
    (hQ : ∀ i, cylHolder α R (tangentialDiffQuot (t i) v u) ≤ (B : ℝ≥0∞))
    {p : Point n} (hp : p ∈ cylinder n R) :
    DifferentiableAt ℝ (fun a : ℝ => u (spineRescale (a • v) 1 p)) 0 := by
  let P (b : ℝ) := spineRescale (b • v) 1 p
  have hP : Continuous P := by
    change Continuous (fun b : ℝ => ((1 : ℝ) * p.1, b • v + (1 : ℝ) • p.2))
    fun_prop
  have hzero : P 0 = p := by simp [P, spineRescale]
  have hm : P ⁻¹' cylinder n R ∈ 𝓝 0 :=
    ((isOpen_Ioo.prod isOpen_ball).preimage hP).mem_nhds (show P 0 ∈ cylinder n R by rw [hzero]; exact hp)
  obtain ⟨c,hc,hcfit⟩ := nhds_basis_closedBall.mem_iff.mp hm
  let a := c / 2
  have ha : 0 < a := half_pos hc
  have hI : Icc (-c) c ⊆ P ⁻¹' cylinder n R := by
    intro b hb
    apply hcfit
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, mem_Icc] using hb
  let I := Icc (-c) c
  have hcc : -c ≤ c := by linarith
  let g (x : ℝ) := u (P (projIcc (-c) c hcc x))
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp (hu.comp hP.continuousOn hI)).comp continuous_projIcc
  have hgEq {b : ℝ} (hb : b ∈ I) : g b = u (P b) := by
    simp only [g, projIcc_of_mem hcc hb]
  have hnear := ((ht.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds 0 ha))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
  let j (i : ℕ) := i + N
  have hsmall (i : ℕ) : |t (j i)| < a := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hN (j i) (Nat.le_add_left ..)
  have hmem {x : ℝ} (hx : x ∈ closedBall 0 a) : x ∈ I := by
    have hx' := abs_le.mp (show |x| ≤ a by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)
    exact ⟨by dsimp [a] at hx'; linarith only [hc,hx'.1], by dsimp [a] at hx'; linarith only [hc,hx'.2]⟩
  have hQEq (i : ℕ) (x : ℝ) (hx : x ∈ closedBall 0 a) :
      (t (j i))⁻¹ • (g (x + t (j i)) - g x) = tangentialDiffQuot (t (j i)) v u (P x) := by
    have hx' := abs_le.mp (show |x| ≤ a by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)
    have hi := abs_lt.mp (hsmall i)
    have hsum : x + t (j i) ∈ I :=
      ⟨by dsimp [a] at hi hx'; linarith only [hi.1,hx'.1], by dsimp [a] at hi hx'; linarith only [hi.2,hx'.2]⟩
    rw [hgEq hsum, hgEq (hmem hx)]
    simp only [tangentialDiffQuot, P, spineRescale, one_mul, one_smul, add_smul, ← add_assoc,
      add_comm (t (j i) • v) (x • v)]
  have hdist (x y : ℝ) : jointDist (P y) (P x) = ‖y-x‖ * ‖v‖ := by
    simp only [P, spineRescale, jointDist, sub_self, abs_zero, zero_add, add_sub_add_right_eq_sub,
      ← sub_smul, norm_smul]
  have hM : 0 ≤ (B : ℝ) * ‖v‖ ^ (α : ℝ) := by positivity
  have htj : Tendsto (fun i => t (j i)) atTop (𝓝[≠] (0 : ℝ)) := ht.comp (tendsto_add_atTop_nat N)
  have hd := differentiableAt_of_quotient_holder hg ha (show 0 < (α:ℝ) from hα) B.coe_nonneg hM
    htj (fun i x hx => by
      rw [hQEq i x hx]
      apply (ENNReal.ofReal_le_ofReal_iff B.coe_nonneg).mp
      rw [ENNReal.ofReal_coe_nnreal]
      exact (le_iSup (fun z : cylinder n R => ENNReal.ofReal ‖tangentialDiffQuot (t (j i)) v u z.val‖)
        ⟨P x, hI (hmem hx)⟩).trans ((le_self_add : cylSup R _ ≤ cylHolder α R _).trans (hQ (j i))))
    (fun i x hx y hy => by
      rw [hQEq i x (ball_subset_closedBall hx), hQEq i y (ball_subset_closedBall hy)]
      have h := norm_sub_of_cylHolder_le (hQ (j i)) (hI (hmem (ball_subset_closedBall hy)))
        (hI (hmem (ball_subset_closedBall hx)))
      rw [hdist, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
      exact h.trans_eq (by ring))
  apply hd.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds 0 ha] with x hx
  exact (hgEq (hmem (ball_subset_closedBall hx))).symm

end Schauder.Analyticity
