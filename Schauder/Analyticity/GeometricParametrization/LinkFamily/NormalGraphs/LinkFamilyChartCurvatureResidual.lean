import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphEllipticEquation

/-! # The scalar-principal graph equation with nonzero curvature -/

namespace Schauder.Analyticity

open Filter Set
open scoped BigOperators Topology ContDiff

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem chartHessian_add {f g : Vec l → Vec d} {p : Vec l}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (a b : Fin l) :
    chartPartial a (chartPartial b (f + g)) p =
      chartPartial a (chartPartial b f) p + chartPartial a (chartPartial b g) p := by
  have he : chartPartial b (f + g) =ᶠ[𝓝 p] chartPartial b f + chartPartial b g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q hq hq'
    simp only [chartPartial, fderiv_add (hq.differentiableAt (by norm_num))
      (hq'.differentiableAt (by norm_num)), add_apply, Pi.add_apply]
  have hd {u : Vec l → Vec d} (hu : ContDiffAt ℝ 2 u p) :
      DifferentiableAt ℝ (chartPartial b u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  change fderiv ℝ _ p _ = _
  rw [he.fderiv_eq, fderiv_add (hd hf) (hd hg)]
  rfl

/-- At a regular spherical graph chart, its unnormalized Hessian contraction
is the moving spherical curvature multiplied by the unnormalized radius. -/
theorem sum_sphericalChartHessianCoefficient_unnormalized_eq_smul_curvature
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : NormalSection Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hu : ContDiffAt ℝ 2 (fun q => (v (A.param i q)).val) p)
    (hEmb : Topology.IsEmbedding (linkDirection v))
    (hReg : Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) :
    let x := linkNormalGraphChart A v i
    let Y := fun q => (A.param i q).val + (v (A.param i q)).val
    ∑ a : Fin l, ∑ b : Fin l,
      sphericalChartHessianCoefficient x p a b (chartPartial a (chartPartial b Y) p) =
      ‖Y p‖ • (sphericalChartMeanCurvature x p).val := by
  intro x Y
  have hY : ContDiffAt ℝ 2 Y p :=
    ((A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)).add hu
  have hn : Y p ≠ 0 := by
    intro he
    have hz := Metric.mem_sphere.mp (linkDirection_mem_sphere v (A.param i p) (hsphere _))
    change dist (‖Y p‖⁻¹ • Y p) 0 = 1 at hz
    simp [he] at hz
  have hC2 : ContDiffAt ℝ 2 (fun q => (x q).val) p :=
    ((hY.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hY
  let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
  have hH (a b : Fin l) : Q (chartPartial a (linkChartVector x b) p) =
      ‖Y p‖⁻¹ • Q (chartPartial a (chartPartial b Y) p) :=
    sphericalChartNormalProjection_hessian_normalize hY hn a b
  have hCurv := sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A v hp hEmb hC2 hReg
  change (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
    Q (chartPartial a (linkChartVector x b) p)) = _ at hCurv
  simp only [hH, smul_comm ((linkChartMetric x p)⁻¹ _ _) (‖Y p‖⁻¹),
    ← Finset.smul_sum] at hCurv
  rw [← hCurv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]
  rfl

set_option maxHeartbeats 800000 in
/-- The nonzero-curvature residual has a scalar inverse-metric principal part
in the fixed chart. Both factors multiplying the residual are the identity
at zero height, and remain invertible when the normal projections are close. -/
theorem linkNormalGraphChart_height_trace_residual
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (v : NormalSection Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hu : ContDiffAt ℝ 2 (fun q => (v (A.param i q)).val) p)
    (hEmb : Topology.IsEmbedding (linkDirection v))
    (hC2 : ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A v i q).val) p)
    (hReg : Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) :
    let x := linkNormalGraphChart A v i
    let u := fun q => (v (A.param i q)).val
    let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
    let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
    let T := ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
      chartPartial a (chartPartial b u) p
    (1 - (Q - P) : Vec d →L[ℝ] Vec d)
      ((1 - (P - Q) : Vec d →L[ℝ] Vec d) T -
        minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p)) =
      ‖(A.param i p).val + u p‖ • (projectedLinkMeanCurvatureInChart A v i p).val := by
  intro x u P Q T
  let f := fun q => (A.param i q).val
  let Y := f + u
  let S := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let H (a b : Fin l) := chartPartial a (chartPartial b u) p
  let C (a b : Fin l) := (chartPartial a (chartPartial b S) p) (u p) +
    (chartPartial b S p) (chartPartial a u p) + (chartPartial a S p) (chartPartial b u p)
  let M := (linkChartMetric x p)⁻¹
  let w := sphericalChartMeanCurvature x p
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  have hS : ContDiffAt ℝ 2 S p := A.contDiffAt_sphericalNormalProjection hunit hp 2
  have hf : ContDiffAt ℝ 2 f p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hfixed : (fun q => S q (u q)) =ᶠ[𝓝 p] u :=
    Eventually.of_forall fun q => Submodule.starProjection_eq_self_iff.mpr
      (v (A.param i q)).property
  have hcomp (a b : Fin l) : H a b - P (H a b) = C a b :=
    sub_projected_second_fderiv_eq_of_eventually_fixed hS hu hfixed
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  have hsplit (a b : Fin l) : (1 - (P - Q) : Vec d →L[ℝ] Vec d) (H a b) =
      Q (H a b) + C a b := by
    rw [← hcomp]
    change H a b - (P (H a b) - Q (H a b)) = _
    abel
  have hgraph := sum_sphericalChartHessianCoefficient_unnormalized_eq_smul_curvature
    A hunit v hp hu hEmb hReg
  change (∑ a : Fin l, ∑ b : Fin l, M a b • Q (chartPartial a (chartPartial b Y) p)) =
    ‖Y p‖ • w.val at hgraph
  have hH (a b : Fin l) : chartPartial a (chartPartial b Y) p =
      chartPartial a (chartPartial b f) p + chartPartial a (chartPartial b u) p :=
    chartHessian_add hf hu a b
  simp only [hH, map_add, smul_add, Finset.sum_add_distrib] at hgraph
  let B := sphericalChartHessianCoefficient (A.param i) p
  let K := sphericalChartHessianCoefficient x p
  let Hf (a b : Fin l) := chartPartial a (chartPartial b f) p
  have hbase := (sphericalChartMeanCurvatureOfJet_eq A hp).trans
    ((coe_sphericalChartMeanCurvature (A.param i) p).trans
      ((A.linkMeanCurvatureTrace_eq_coord i ⟨p, hp⟩).symm.trans (hmin.2.2 i ⟨p, hp⟩)))
  change (∑ a : Fin l, ∑ b : Fin l, B a b (Hf a b)) = 0 at hbase
  have hforce :
      minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p) =
        -(∑ a : Fin l, ∑ b : Fin l, K a b (Hf a b)) +
        ∑ a : Fin l, ∑ b : Fin l, M a b • C a b := by
    change (∑ a : Fin l, ∑ b : Fin l, ((B a b - K a b) (Hf a b) + M a b • C a b)) = _
    simp only [sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hbase, zero_sub]
  have htrace : (1 - (P - Q) : Vec d →L[ℝ] Vec d) T =
      (∑ a : Fin l, ∑ b : Fin l, M a b • Q (H a b)) +
      ∑ a : Fin l, ∑ b : Fin l, M a b • C a b := by
    change (1 - (P - Q) : Vec d →L[ℝ] Vec d)
      (∑ a : Fin l, ∑ b : Fin l, M a b • H a b) = _
    simp only [map_sum, map_smul, hsplit, smul_add, Finset.sum_add_distrib]
  have hres : (1 - (P - Q) : Vec d →L[ℝ] Vec d) T -
      minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p) = ‖Y p‖ • w.val := by
    rw [htrace, hforce, ← hgraph]
    change _ = (∑ a : Fin l, ∑ b : Fin l, K a b (Hf a b)) +
      ∑ a : Fin l, ∑ b : Fin l, M a b • Q (H a b)
    abel
  have hQ : Q w.val = w.val := by
    have hproj := congrArg (fun N : Submodule ℝ (Vec d) => N.starProjection)
      (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
        A v hp hEmb hC2 hReg)
    change (sphericalNormalFiber (range (linkDirection v)) (x p)).starProjection = Q at hproj
    rw [← hproj]
    exact Submodule.starProjection_eq_self_iff.mpr w.property
  rw [hres, map_smul]
  change ‖Y p‖ • (w.val - (Q w.val - P w.val)) = ‖Y p‖ • P w.val
  rw [hQ]
  congr 1
  abel

end
end Schauder.Analyticity
