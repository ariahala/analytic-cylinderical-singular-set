import Schauder.Geometry.Sphere.LowModes.HmTranslationChartGradient
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open scoped InnerProductSpace

/-- The tangent projection of an ambient gradient represents the derivative
of the restricted scalar function in every chart coordinate direction. -/
theorem LinkAtlas.hmProjectedAmbientGradient_pair_chartVector
    (P : LinkAtlas 2 hmSphere) (i : Fin P.count) {p : Vec 2}
    (hp : p ∈ (P.param i).source) (a : Fin 2) {F : Vec 3 → ℝ} {g : Vec 3}
    (hF : HasFDerivAt F (innerSL ℝ g) ((P.param i) p).val) :
    ⟪hmTangentProjection ((P.param i) p) g, linkChartVector (P.param i) a p⟫_ℝ =
      chartPartial a (fun q => F ((P.param i) q).val) p := by
  let f (q : Vec 2) := ((P.param i) q).val
  let e : Vec 2 := EuclideanSpace.single a 1
  have hsphere (θ : hmSphere) : ‖θ.val‖ = 1 := by
    have h := Metric.mem_sphere.mp θ.property
    rwa [dist_zero_right] at h
  have hf : HasFDerivAt f (fderiv ℝ f p) p :=
    ((P.smooth_param i 1).contDiffAt ((P.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hcomp : HasFDerivAt (fun q => F (f q))
      ((innerSL ℝ g).comp (fderiv ℝ f p)) p :=
    hF.comp p hf
  have hrad : ⟪f p, fderiv ℝ f p e⟫_ℝ = 0 :=
    P.inner_chartDerivative_radial_eq_zero hsphere hp e
  change ⟪g - ⟪g, f p⟫_ℝ • f p, fderiv ℝ f p e⟫_ℝ =
    fderiv ℝ (fun q => F (f q)) p e
  rw [inner_sub_left, real_inner_smul_left, hrad, mul_zero, sub_zero,
    hcomp.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

end Schauder
