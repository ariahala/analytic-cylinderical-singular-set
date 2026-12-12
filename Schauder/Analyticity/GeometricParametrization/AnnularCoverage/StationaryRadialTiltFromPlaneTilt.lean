import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryPlaneCutoff

/-! # Comparing radial tilt to tilt from a fixed comparison plane -/

namespace Schauder.Analyticity

open scoped RealInnerProductSpace

variable {D : ℕ}

/-- The two trace expressions for tilt agree when the tangent plane and the
comparison plane have the same dimension. -/
theorem trace_starProjection_complement_comp_eq_of_trace_eq (P Q : Submodule ℝ (Vec D))
    (htrace : LinearMap.trace ℝ (Vec D) P.starProjection.toLinearMap =
      LinearMap.trace ℝ (Vec D) Q.starProjection.toLinearMap) :
    LinearMap.trace ℝ (Vec D) (Q.starProjection.comp Pᗮ.starProjection).toLinearMap =
      LinearMap.trace ℝ (Vec D) (Qᗮ.starProjection.comp P.starProjection).toLinearMap := by
  rw [P.starProjection_orthogonal, Q.starProjection_orthogonal,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub, map_sub, map_sub, htrace]

set_option maxHeartbeats 600000 in
/-- If `v` lies in the comparison plane, the perpendicular radial length of
`x` is bounded by the height from `v` and the fixed-plane tilt. -/
theorem norm_sq_radialProjection_le_height_add_planeTilt (P Q : Submodule ℝ (Vec D))
    (htrace : LinearMap.trace ℝ (Vec D) P.starProjection.toLinearMap =
      LinearMap.trace ℝ (Vec D) Q.starProjection.toLinearMap)
    (x v : Vec D) (hv : v ∈ Q) :
    ‖x - P.starProjection x‖ ^ 2 ≤ 2 * ‖x - v‖ ^ 2 +
      2 * LinearMap.trace ℝ (Vec D) (Qᗮ.starProjection.comp P.starProjection).toLinearMap * ‖v‖ ^ 2 := by
  have hV := norm_sq_starProjection_comp_le_trace_mul_norm_sq Q Pᗮ v
  rw [Q.starProjection_eq_self_iff.mpr hv, trace_starProjection_complement_comp_eq_of_trace_eq P Q htrace] at hV
  have hContract : ‖Pᗮ.starProjection (x - v)‖ ≤ ‖x - v‖ := Pᗮ.norm_starProjection_apply_le (x - v)
  have hx : ‖Pᗮ.starProjection x‖ ≤ ‖x - v‖ + ‖Pᗮ.starProjection v‖ := by
    calc
      _ = ‖Pᗮ.starProjection (x - v) + Pᗮ.starProjection v‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖Pᗮ.starProjection (x - v)‖ + ‖Pᗮ.starProjection v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hContract le_rfl
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hx
  rw [← P.starProjection_orthogonal_val]
  nlinarith only [hs,hV,sq_nonneg (‖x - v‖ - ‖Pᗮ.starProjection v‖)]

end Schauder.Analyticity
