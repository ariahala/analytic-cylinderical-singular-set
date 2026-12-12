import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMeanCurvatureJets

/-! The two-jet mean-curvature formula in the charts of an embedded normal graph. -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- The moving normal fiber of an embedded regular graph chart is the
orthogonal complement of the augmented chart derivative. -/
theorem sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hC2 : ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A v i q).val) p)
    (hreg : Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) :
    let x := linkNormalGraphChart A v i
    sphericalNormalFiber (range (linkDirection v)) (x p) =
      (sphericalChartRadialDifferential l d
        ((x p).val, fderiv ℝ (fun q => (x q).val) p)).rangeᗮ := by
  intro x
  let e := (A.param i).trans hEmbed.toHomeomorph.toOpenPartialHomeomorph
  have heSource : p ∈ e.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp, mem_univ _⟩
  have he (q : Vec l) : e q = x q := by
    apply Subtype.ext
    rfl
  have heC2 : ContDiffAt ℝ 2 (fun q => (e q).val) p := by
    simpa only [he] using hC2
  have heReg : Function.Injective (fderiv ℝ (fun q => (e q).val) p) := by
    simpa only [he] using hreg
  have hT : linkTangentFiber (range (linkDirection v)) (x p) =
      (fderiv ℝ (fun q => (x q).val) p).toLinearMap.range := by
    simpa only [he] using linkTangentFiber_eq_range_of_regularChart e heSource heC2 heReg
  rw [range_sphericalChartRadialDifferential, sphericalNormalFiber, Submodule.span_insert,
    ← linkTangentFiber, hT]

/-- For an embedded regular graph chart, its two-jet curvature formula
equals the geometric spherical mean curvature. -/
theorem sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hC2 : ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A v i q).val) p)
    (hreg : Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) :
    sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (linkNormalGraphChart A v i) p) =
      (sphericalChartMeanCurvature (linkNormalGraphChart A v i) p).val := by
  have hP := congrArg (fun W : Submodule ℝ (Vec d) => W.starProjection)
    (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
      A v hp hEmbed hC2 hreg)
  rw [coe_sphericalChartMeanCurvature]
  unfold sphericalChartMeanCurvatureOfJet sphericalChartTwoJet
  dsimp only
  rw [← hP]
  all_goals rfl

/-- A geometrically minimal embedded graph solves the two-jet curvature equation. -/
theorem sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq_zero_of_isC2MinimalLinkGraph
    (A : LinkAtlas l Γ) {v : NormalSection Γ} (h : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (linkNormalGraphChart A v i) p) = 0 := by
  let f (q : Vec l) := (A.param i q).val + (v (A.param i q)).val
  have hnear := (A.param i).open_source.mem_nhds hp
  have hf : ContDiffAt ℝ 2 f p :=
    ((A.smooth_param i 2).contDiffAt hnear).add (((h.2.2 i).1).contDiffAt hnear)
  have hsphere : linkDirection v (A.param i p) ∈ Metric.sphere (0 : Vec d) 1 :=
    h.2.1 (mem_range_self (A.param i p))
  have hf_ne : f p ≠ 0 := by
    intro hz
    have hunit := Metric.mem_sphere.mp hsphere
    change dist (‖f p‖⁻¹ • f p) 0 = 1 at hunit
    simp [hz] at hunit
  have hx : ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A v i q).val) p :=
    ((hf.norm ℝ hf_ne).inv (norm_ne_zero_iff.mpr hf_ne)).smul hf
  rw [sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A v hp h.1 hx
    ((h.2.2 i).2 p hp).1, coe_sphericalChartMeanCurvature]
  exact ((h.2.2 i).2 p hp).2

end Schauder.Analyticity
