import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureTraceChange
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyGraphChartTransition

/-! # Projected link curvature on chart overlaps -/

namespace Schauder.Analyticity

open Set
open scoped BigOperators ContDiff InnerProductSpace

variable {d l : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 800000 in
/-- The moving spherical mean curvature agrees in ambient coordinates on overlapping
regular charts of the same embedded normal graph. -/
theorem sphericalChartMeanCurvature_val_eq_on_overlap
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i j : Fin A.count} {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (hbase : A.param i p = A.param j q) (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hCi : ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v i z).val) p)
    (hCj : ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v j z).val) q)
    (hRegi : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v i z).val) p))
    (hRegj : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v j z).val) q)) :
    (sphericalChartMeanCurvature (linkNormalGraphChart A v i) p).val =
      (sphericalChartMeanCurvature (linkNormalGraphChart A v j) q).val := by
  let xi := linkNormalGraphChart A v i
  let xj := linkNormalGraphChart A v j
  let D := fderiv ℝ (fun z => (xj z).val) q
  let H := fderiv ℝ (fderiv ℝ (fun z => (xj z).val)) q
  let Q := (sphericalNormalFiber (range (linkDirection v)) (xj q)).starProjection
  let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
  have hx : xi p = xj q := Subtype.ext (congrArg (linkDirection v) hbase)
  have hKill (t : Vec l) : Q (D t) = 0 := by
    change (sphericalNormalFiber (range (linkDirection v)) (xj q)).starProjection (D t) = 0
    rw [sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
      A v hq hEmbed hCj hRegj]
    apply Submodule.starProjection_orthogonal_apply_eq_zero
    change D t ∈ (sphericalChartRadialDifferential l d ((xj q).val, D)).range
    rw [range_sphericalChartRadialDifferential]
    exact Submodule.mem_sup_right ⟨t, rfl⟩
  obtain ⟨L, hFirst, hSecond⟩ :=
    linkNormalGraphChart_transition_derivatives A v hp hq hbase hCj hRegi
  have hMetricI : linkChartMetric xi p = Matrix.gram ℝ (fun a : Fin l => D (L (e a))) := by
    change Matrix.gram ℝ (fun a : Fin l => fderiv ℝ (fun z => (xi z).val) p (e a)) = _
    exact congrArg (Matrix.gram ℝ) (funext fun a => hFirst (e a))
  have hMetricJ : linkChartMetric xj q = Matrix.gram ℝ (fun a : Fin l => D (e a)) := rfl
  have hFormI (a b : Fin l) :
      linkSecondFormCoordChart xi a b p = Q (H (L (e a)) (L (e b))) := by
    change (sphericalNormalFiber (range (linkDirection v)) (xi p)).starProjection
      (chartPartial a (chartPartial b (fun z => (xi z).val)) p) = _
    rw [hx, chartPartial_chartPartial_eq_fderiv_fderiv_apply hCi, hSecond (e a) (e b)]
    change Q (H (L (e a)) (L (e b)) + D _) = _
    rw [map_add, hKill, add_zero]
  have hFormJ (a b : Fin l) : linkSecondFormCoordChart xj a b q = Q (H (e a) (e b)) := by
    exact congrArg Q (chartPartial_chartPartial_eq_fderiv_fderiv_apply hCj a b)
  change (sphericalChartMeanCurvature xi p).val = (sphericalChartMeanCurvature xj q).val
  apply ext_inner_left ℝ
  intro w
  let B : LinearMap.BilinForm ℝ (Vec l) := LinearMap.mk₂ ℝ (fun a b => ⟪w, Q (H a b)⟫_ℝ)
    (by intro a₁ a₂ b; simp only [map_add, add_apply, inner_add_right])
    (by intro c a b; simp only [map_smul, smul_apply, real_inner_smul_right,
      smul_eq_mul])
    (by intro a b₁ b₂; simp only [map_add, inner_add_right])
    (by intro c a b; simp only [map_smul, real_inner_smul_right, smul_eq_mul])
  simp only [coe_sphericalChartMeanCurvature, hMetricI, hMetricJ, hFormI, hFormJ,
    inner_sum, real_inner_smul_right]
  simpa only [B, LinearMap.mk₂_apply] using
    sum_inverseGram_chart_bilinForm_of_comp_linearEquiv D hRegj L B

/-- At a shared base point, two regular charts of the same embedded `C²`
normal graph give the same ambient value of the original-normal projected
mean curvature. -/
theorem projectedLinkMeanCurvatureInChart_val_eq_on_overlap
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i j : Fin A.count} {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (hbase : A.param i p = A.param j q) (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hCi : ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v i z).val) p)
    (hCj : ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v j z).val) q)
    (hRegi : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v i z).val) p))
    (hRegj : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v j z).val) q)) :
    (projectedLinkMeanCurvatureInChart A v i p).val =
      (projectedLinkMeanCurvatureInChart A v j q).val := by
  change (sphericalNormalFiber Γ (A.param i p)).starProjection
      (sphericalChartMeanCurvature (linkNormalGraphChart A v i) p).val =
    (sphericalNormalFiber Γ (A.param j q)).starProjection
      (sphericalChartMeanCurvature (linkNormalGraphChart A v j) q).val
  rw [sphericalChartMeanCurvature_val_eq_on_overlap A v hp hq hbase hEmbed hCi hCj hRegi hRegj,
    hbase]

end Schauder.Analyticity
