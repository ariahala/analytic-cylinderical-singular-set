import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Schauder.Analyticity.Foundations.ModelCone.Cylinders
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Spherical graph normalization for the analytic link family
-/

namespace Schauder.Analyticity

open Filter Set
open scoped InnerProductSpace Topology

variable {d : ℕ} {Γ : Set (Vec d)}

private theorem inner_radial_normal (θ : Γ) (u : sphericalNormalFiber Γ θ) :
    ⟪θ.val, u.val⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (mem_insert θ.val (linkVelocities Γ θ))) u.property

/-- Normalizing the height graph puts each point back on the unit sphere. -/
theorem linkDirection_mem_sphere (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    linkDirection v θ ∈ Metric.sphere (0 : Vec d) 1 := by
  have hsq : ‖θ.val + (v θ).val‖ ^ 2 = 1 + ‖(v θ).val‖ ^ 2 := by
    simp only [norm_add_sq_real, inner_radial_normal θ (v θ), hθ, one_pow, mul_zero, add_zero]
  have hn : ‖θ.val + (v θ).val‖ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    linarith [sq_nonneg ‖(v θ).val‖]
  rw [Metric.mem_sphere, dist_zero_right]
  simp only [linkDirection, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ hn

private theorem analyticAt_sqrt_one : AnalyticAt ℝ Real.sqrt 1 := by
  apply (TauCeti.analyticAt_sqrtNearOne (A := ℝ)).congr
  apply TauCeti.eventually_sqrtNearOne_eq_of_tendsto
  · simpa only [Real.sqrt_one] using (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
    exact Real.mul_self_sqrt hx.le

/-- The ambient radial normalization is analytic at each unit vector. -/
theorem analyticAt_sphericalNormalization {x : Vec d} (hx : ‖x‖ = 1) :
    AnalyticAt ℝ (fun y : Vec d => ‖y‖⁻¹ • y) x := by
  have hsq : AnalyticAt ℝ (fun y : Vec d => ‖y‖ ^ 2) x := by
    have h := ((innerSL ℝ (E := Vec d)).analyticAt_bilinear (x, x)).comp₂ analyticAt_id analyticAt_id
    exact h.congr (Eventually.of_forall fun y => real_inner_self_eq_norm_sq y)
  have hnorm : AnalyticAt ℝ (fun y : Vec d => ‖y‖) x := by
    have h := analyticAt_sqrt_one.comp_of_eq hsq (by rw [hx, one_pow])
    exact h.congr (Eventually.of_forall fun y => Real.sqrt_sq (norm_nonneg y))
  exact (hnorm.inv (by rw [hx]; exact one_ne_zero)).smul analyticAt_id

private theorem hasFDerivAt_sphericalNormalization_of_const_norm_fderiv
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {L : E →L[ℝ] V} {a : E} (hf : HasFDerivAt f L a)
    (hnorm : HasFDerivAt (fun x => ‖f x‖) (0 : E →L[ℝ] ℝ) a) (ha : ‖f a‖ = 1) :
    HasFDerivAt (fun x => ‖f x‖⁻¹ • f x) L a := by
  have hinv : HasFDerivAt (fun x => ‖f x‖⁻¹) (0 : E →L[ℝ] ℝ) a := by
    have h : HasDerivAt (fun y : ℝ => y⁻¹) (-(‖f a‖ ^ 2)⁻¹) ‖f a‖ :=
      hasDerivAt_inv (ha ▸ one_ne_zero)
    simpa only [Function.comp_def, smul_zero] using h.comp_hasFDerivAt a hnorm
  simpa only [Pi.smul_def', ha, inv_one, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] using
    hinv.smul hf

set_option maxHeartbeats 600000 in
/-- The spherical graph parametrization has the normal inclusion as its
height derivative at zero. -/
theorem hasFDerivAt_linkDirection_normalHeight (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    HasFDerivAt (fun u : sphericalNormalFiber Γ θ => ‖θ.val + u.val‖⁻¹ • (θ.val + u.val))
      (sphericalNormalFiber Γ θ).subtypeL 0 := by
  let L : sphericalNormalFiber Γ θ →L[ℝ] Vec d := (sphericalNormalFiber Γ θ).subtypeL
  let f (u : sphericalNormalFiber Γ θ) := θ.val + u.val
  have hf : HasFDerivAt f L 0 := L.hasFDerivAt.const_add θ.val
  have hf₀ : f 0 = θ.val := by simp [f]
  have hcomp : (innerSL ℝ (f 0)).comp L = 0 := by
    ext u
    rw [ContinuousLinearMap.comp_apply, hf₀, zero_apply]
    exact inner_radial_normal θ u
  have hsq : HasFDerivAt (fun u => ‖f u‖ ^ 2) (0 : sphericalNormalFiber Γ θ →L[ℝ] ℝ) 0 := by
    simpa only [hcomp, smul_zero] using hf.norm_sq
  have hnorm : HasFDerivAt (fun u => ‖f u‖) (0 : sphericalNormalFiber Γ θ →L[ℝ] ℝ) 0 := by
    have h := hsq.sqrt (by rw [hf₀, hθ, one_pow]; exact one_ne_zero)
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, smul_zero] using h
  change HasFDerivAt (fun u => ‖f u‖⁻¹ • f u) L 0
  exact hasFDerivAt_sphericalNormalization_of_const_norm_fderiv hf hnorm (by rw [hf₀]; exact hθ)

end Schauder.Analyticity
