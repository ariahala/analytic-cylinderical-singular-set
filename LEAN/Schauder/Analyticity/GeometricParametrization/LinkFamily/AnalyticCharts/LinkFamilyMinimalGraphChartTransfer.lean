import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature
import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas

/-! # Minimality in the charts induced by a spherical normal graph -/

namespace Schauder.Analyticity

open Set Metric
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The trace of the spherical second form vanishes in every regular atlas of
an embedded minimal spherical link. -/
private theorem linkMeanCurvatureTrace_zero_other_atlas {Λ : Set (Vec d)}
    (B G : LinkAtlas l Λ) (hB : is_minimal_spherical_link B)
    (i : Fin G.count) (p : (G.param i).source) : linkMeanCurvatureTrace G i p = 0 := by
  have hunit (θ : Λ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hB.2.1 θ.property)
  obtain ⟨j, hj⟩ := B.covers (G.param i p)
  let q : (B.param j).source := ⟨(B.param j).symm (G.param i p), (B.param j).map_target hj⟩
  have hpoint : G.param i p = B.param j q := ((B.param j).right_inv hj).symm
  calc
    linkMeanCurvatureTrace G i p = linkMeanCurvatureTrace B j q :=
      Finset.sum_congr rfl fun a _ ↦ G.linkSecondFormFrame_eq_for_other_atlas B hunit i j p q hpoint a a
    _ = 0 := hB.2.2 j q

/-- A smooth spherical normal graph with minimal cone link has zero spherical
mean curvature in the charts induced from the base link. -/
theorem isC2MinimalLinkGraph_of_isMinimalLinkGraph (A : LinkAtlas l Γ)
    (v : SmoothNormalSection A) (hv : isMinimalLinkGraph A v) : isC2MinimalLinkGraph A v.val := by
  obtain ⟨hemb, hreg, B, hB⟩ := hv
  let e (i : Fin A.count) := (A.param i).trans hemb.toHomeomorph.toOpenPartialHomeomorph
  have hsrc (i : Fin A.count) : (e i).source = (A.param i).source := by
    exact ((A.param i).trans_source hemb.toHomeomorph.toOpenPartialHomeomorph).trans
      (inter_eq_left.mpr fun _ _ ↦ mem_univ _)
  have hval (i : Fin A.count) (q : Vec l) : (e i q).val = linkDirection v.val (A.param i q) := rfl
  let G : LinkAtlas l (range (linkDirection v.val)) :=
    { count := A.count
      param := e
      compact_link := B.compact_link
      covers := by
        rintro ⟨_, θ, rfl⟩
        obtain ⟨i, hi⟩ := A.covers θ
        let q := (A.param i).symm θ
        have hq : q ∈ (e i).source := (hsrc i).symm ▸ (A.param i).map_target hi
        have heq : e i q = ⟨linkDirection v.val θ, θ, rfl⟩ := by
          apply Subtype.ext
          rw [hval, (A.param i).right_inv hi]
        exact ⟨i, heq ▸ (e i).map_source hq⟩
      smooth_param := by
        intro i m p hp
        rw [hsrc] at hp
        let f (q : Vec l) := (A.param i q).val + (v.val (A.param i q)).val
        have hnear := (A.param i).open_source.mem_nhds hp
        have hf : ContDiffAt ℝ m f p :=
          ((A.smooth_param i m).contDiffAt hnear).add ((v.property i m).contDiffAt hnear)
        have hne : f p ≠ 0 := by
          intro hz
          have hunit := Metric.mem_sphere.mp (hB.1.2.1 (mem_range_self (A.param i p)))
          change dist (‖f p‖⁻¹ • f p) 0 = 1 at hunit
          simp [hz] at hunit
        exact (((hf.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hf).contDiffWithinAt
      regular_param := fun i p hp ↦ hreg i p (hsrc i ▸ hp) }
  refine ⟨hemb, hB.1.2.1, fun i ↦ ⟨v.property i 2, fun p hp ↦ ⟨hreg i p hp, ?_⟩⟩⟩
  let z : (G.param i).source := ⟨p, (hsrc i).symm ▸ hp⟩
  exact (G.linkMeanCurvatureTrace_eq_coord i z).symm.trans
    (linkMeanCurvatureTrace_zero_other_atlas B G hB.1 i z)

end Schauder.Analyticity
