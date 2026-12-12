import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.AnalyticLinkFamily
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-!
# Pulled-back spherical mean curvature in link charts

The chart formula for equation `app:eq:link-mean-curvature-map` contracts
the spherical second fundamental form with the inverse induced metric,
then projects onto the fixed normal fiber of the original link.
-/

namespace Schauder.Analyticity

open Set
open scoped BigOperators

noncomputable section

variable {l d : ℕ} {Γ Λ : Set (Vec d)}

/-- The chart formula for the spherical mean-curvature vector, valued in
the normal fiber of the parametrized link. -/
def sphericalChartMeanCurvature (x : Vec l → Γ) (p : Vec l) : sphericalNormalFiber Γ (x p) :=
  ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
    (sphericalNormalFiber Γ (x p)).orthogonalProjectionOnto
      (chartPartial a (linkChartVector x b) p)

theorem coe_sphericalChartMeanCurvature (x : Vec l → Γ) (p : Vec l) :
    (sphericalChartMeanCurvature x p).val =
      ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
        linkSecondFormCoordChart x a b p := by
  simp only [sphericalChartMeanCurvature, Submodule.coe_sum, Submodule.coe_smul,
    linkSecondFormCoordChart, Submodule.starProjection_apply]

/-- Original chart coordinates parametrizing the image of the spherical graph. -/
def linkNormalGraphChart (A : LinkAtlas l Γ) (v : NormalSection Γ) (i : Fin A.count)
    (p : Vec l) : range (linkDirection v) :=
  ⟨linkDirection v (A.param i p), A.param i p, rfl⟩

/-- Pull back the moving spherical mean curvature in the graph chart and
project onto the fixed normal fiber of the original link. -/
def projectedLinkMeanCurvatureInChart (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (i : Fin A.count) (p : Vec l) : sphericalNormalFiber Γ (A.param i p) :=
  (sphericalNormalFiber Γ (A.param i p)).orthogonalProjectionOnto
    (sphericalChartMeanCurvature (linkNormalGraphChart A v i) p).val

theorem coe_projectedLinkMeanCurvatureInChart (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (i : Fin A.count) (p : Vec l) :
    (projectedLinkMeanCurvatureInChart A v i p).val =
      let x := linkNormalGraphChart A v i
      (sphericalNormalFiber Γ (A.param i p)).starProjection
        (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
          linkSecondFormCoordChart x a b p) := by
  rw [projectedLinkMeanCurvatureInChart, ← Submodule.starProjection_apply,
    coe_sphericalChartMeanCurvature]

/-- A minimal graph in the sense used by Lemma 3.1 solves the projected
chart equation. -/
theorem projectedLinkMeanCurvatureInChart_eq_zero_of_isC2MinimalLinkGraph
    (A : LinkAtlas l Γ) {v : NormalSection Γ} (h : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    projectedLinkMeanCurvatureInChart A v i p = 0 := by
  have hz : (sphericalChartMeanCurvature (linkNormalGraphChart A v i) p).val = 0 := by
    rw [coe_sphericalChartMeanCurvature]
    exact ((h.2.2 i).2 p hp).2
  rw [projectedLinkMeanCurvatureInChart, hz, map_zero]

/-- A projection gap smaller than one makes the fixed projection injective
on the moving normal fiber. This gives the local zero-equation equivalence
needed before applying the implicit function theorem. -/
theorem projectedLinkMeanCurvatureInChart_eq_zero_iff_of_projection_gap
    (A : LinkAtlas l Γ) (v : NormalSection Γ) (i : Fin A.count) (p : Vec l)
    (hgap : ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
      (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphChart A v i p)).starProjection‖ < 1) :
    projectedLinkMeanCurvatureInChart A v i p = 0 ↔
      sphericalChartMeanCurvature (linkNormalGraphChart A v i) p = 0 := by
  let x := linkNormalGraphChart A v i
  let w := sphericalChartMeanCurvature x p
  let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
  let Q := (sphericalNormalFiber (range (linkDirection v)) (x p)).starProjection
  change ‖P - Q‖ < 1 at hgap
  change projectedLinkMeanCurvatureInChart A v i p = 0 ↔ w = 0
  constructor
  · intro hm
    have hP : P w.val = 0 := congrArg Subtype.val hm
    have hQ : Q w.val = w.val := Submodule.starProjection_eq_self_iff.mpr w.property
    have he : (P - Q) w.val = -w.val := by
      simp only [ContinuousLinearMap.sub_apply, hP, hQ, zero_sub]
    have hbound := (P - Q).le_opNorm w.val
    rw [he, norm_neg] at hbound
    by_contra hn
    have hpos : 0 < ‖w.val‖ := norm_pos_iff.mpr (fun hv => hn (Subtype.ext hv))
    exact (not_lt_of_ge hbound) (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hgap hpos)
  · intro hw
    change (sphericalNormalFiber Γ (A.param i p)).orthogonalProjectionOnto w.val = 0
    rw [hw]
    exact map_zero _

private theorem coe_sphericalChartMeanCurvature_congr (hΓ : Γ = Λ)
    {x : Vec l → Γ} {y : Vec l → Λ}
    (hxy : (fun q => (x q).val) = fun q => (y q).val) (p : Vec l) :
    (sphericalChartMeanCurvature x p).val = (sphericalChartMeanCurvature y p).val := by
  subst Λ
  have h : x = y := funext fun q => Subtype.ext (congrFun hxy q)
  rw [h]

/-- At zero height the projected mean-curvature map vanishes on the
minimal model link. -/
theorem projectedLinkMeanCurvatureInChart_zero (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (i : Fin A.count) {p : Vec l}
    (hp : p ∈ (A.param i).source) : projectedLinkMeanCurvatureInChart A 0 i p = 0 := by
  have hdir (θ : Γ) : linkDirection (0 : NormalSection Γ) θ = θ.val := by
    have hθ : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
    simp [linkDirection, hθ]
  have hΓ : range (linkDirection (0 : NormalSection Γ)) = Γ := by
    ext u
    constructor
    · rintro ⟨θ, rfl⟩
      rw [hdir]
      exact θ.property
    · intro hu
      exact ⟨⟨u, hu⟩, hdir ⟨u, hu⟩⟩
  have hx : (fun q => (linkNormalGraphChart A 0 i q).val) =
      fun q => ((A.param i) q).val :=
    funext fun q => hdir ((A.param i) q)
  have he := coe_sphericalChartMeanCurvature_congr hΓ hx p
  have hz : (sphericalChartMeanCurvature (A.param i) p).val = 0 :=
    (coe_sphericalChartMeanCurvature (A.param i) p).trans
      ((A.linkMeanCurvatureTrace_eq_coord i ⟨p, hp⟩).symm.trans (hmin.2.2 i ⟨p, hp⟩))
  rw [projectedLinkMeanCurvatureInChart, he, hz, map_zero]

end

end Schauder.Analyticity
