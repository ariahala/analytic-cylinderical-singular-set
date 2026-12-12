import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyPolarNormalTransport
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureZero

/-! # Polar transport of the normal fibers of small spherical graphs -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped ContDiff NNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The point on the moving link represented by a point of the reference link. -/
def linkNormalGraphPoint (v : NormalSection Γ) (θ : Γ) : range (linkDirection v) :=
  ⟨linkDirection v θ, ⟨θ, rfl⟩⟩

/-- An ambient formula whose restriction is normal transport. Its definition
uses only the actual normal fibers, independently of chart choices. -/
def linkPolarNormalTransportAt (v : NormalSection Γ) (θ : Γ) : Vec d →L[ℝ] Vec d :=
  projectionPolarTransport (sphericalNormalFiber Γ θ).starProjection
    (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v θ)).starProjection

private theorem sphericalNormalFiber_projection_congr {S T : Set (Vec d)}
    (h : S = T) (x : S) (y : T) (hxy : x.val = y.val) :
    (sphericalNormalFiber S x).starProjection = (sphericalNormalFiber T y).starProjection := by
  subst T
  have heq : x = y := Subtype.ext hxy
  rw [heq]

/-- At the reference graph the polar transport is the identity. -/
@[simp] theorem linkPolarNormalTransportAt_zero (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (θ : Γ) :
    linkPolarNormalTransportAt (0 : NormalSection Γ) θ = 1 := by
  have hdir (ζ : Γ) : linkDirection (0 : NormalSection Γ) ζ = ζ.val := by
    simp [linkDirection, hsphere ζ]
  have hset : range (linkDirection (0 : NormalSection Γ)) = Γ := by
    ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      rw [hdir]
      exact ζ.property
    · intro hx
      exact ⟨⟨x, hx⟩, hdir ⟨x, hx⟩⟩
  have hproj := sphericalNormalFiber_projection_congr hset
    (linkNormalGraphPoint (0 : NormalSection Γ) θ) θ (hdir θ)
  rw [linkPolarNormalTransportAt, hproj]
  exact projectionPolarTransport_self _ (Submodule.isIdempotentElem_starProjection _)

/-- The ambient transport restricts to a linear isometry onto the moving
spherical normal fiber whenever the two projections are within unit distance. -/
theorem exists_linkPolarNormalTransportAt_isometry (v : NormalSection Γ) (θ : Γ)
    (hgap : ‖(sphericalNormalFiber Γ θ).starProjection -
      (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v θ)).starProjection‖ < 1) :
    ∃ U : sphericalNormalFiber Γ θ ≃ₗᵢ[ℝ]
        sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v θ),
      ∀ x : sphericalNormalFiber Γ θ, (U x).val = linkPolarNormalTransportAt v θ x.val :=
  exists_projectionPolarTransport_linearIsometryEquiv _ _ hgap

open private exists_normalProjection_gap_on_compact from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureZero

set_option maxHeartbeats 1000000 in
/-- One bound on the compatible height puts the actual reference and moving
normal projections within unit distance at every point of the link. -/
theorem AnnularChartCover.exists_normalProjectionGap_on_chart_cover
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ ε > (0 : ℝ), ∀ (V : LinkHolderChartHeights C α), ‖V‖ < ε → ∀ v : NormalSection Γ,
      (∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V j q) →
      ∀ θ : Γ, ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection v)) (linkNormalGraphPoint v θ)).starProjection‖ < 1 := by
  have hcore (j : Fin C.count) : C.curvatureChartCore j ⊆ (C.heightChartOpens j : Set (Vec l)) :=
    closedBall_subset_ball (by have h := (C.good j).1; linarith)
  have hsource (j : Fin C.count) : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (hcore j).trans (ball_subset_closedBall.trans (C.good j).2)
  choose δ hδ hgap using fun j => exists_normalProjection_gap_on_compact A hsphere (C.index j)
    (isCompact_closedBall _ _) (hsource j)
  obtain ⟨r, hr, hreg⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  have hnear (t : ℝ) (ht : 0 < t) :
      ∀ᶠ V : LinkHolderChartHeights C α in 𝓝 0, ‖V‖ < t :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : LinkHolderChartHeights C α) ht)
      (fun _ hV => mem_ball_zero_iff.mp hV)
  have hsmall := (hnear r hr).and (Filter.eventually_all.mpr fun j => hnear (δ j) (hδ j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨ε, hε, ?_⟩
  intro V hV v hv θ
  obtain ⟨hVr, hVδ⟩ := hball V (mem_ball_zero_iff.mpr hV)
  obtain ⟨he, hg⟩ := hreg V hVr v hv
  obtain ⟨j, p, hp, rfl⟩ := C.covers θ
  let p₀ : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
  let q : C.heightChartOpens j := ⟨p, hcore j p₀.property⟩
  let u := fun y => (v (A.param (C.index j) y)).val
  have hd : DifferentiableAt ℝ u p :=
    (((V j).contDiffOn (g := u) (hv j)).contDiffAt ((C.heightChartOpens j).isOpen.mem_nhds
      q.property)).differentiableAt (by decide)
  have hD : ‖fderiv ℝ u p‖ ≤ ‖V j‖ := by
    simpa only [norm_iteratedFDeriv_one] using
      (V j).norm_iteratedFDeriv_apply_le (hv j) (i := 1) (by decide) q
  have hval : ‖u p‖ ≤ ‖V j‖ := by
    change ‖(v (A.param (C.index j) q)).val‖ ≤ _
    rw [hv j q]
    exact (V j).norm_apply_le q
  have hj := (norm_le_pi_norm V j).trans_lt (hVδ j)
  change ‖(sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection -
    (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphChart A v (C.index j) p)).starProjection‖ < 1
  rw [sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
    A v (hsource j p₀.property) he (hg j p₀).1 (hg j p₀).2]
  exact hgap j v p p₀.property hd (hval.trans_lt hj) (hD.trans_lt hj)


/-- One bound on the compatible height gives normal transport onto the
actual moving normal fiber at every point. -/
theorem AnnularChartCover.exists_linkPolarNormalTransport_on_chart_cover
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ ε > (0 : ℝ), ∀ (V : LinkHolderChartHeights C α), ‖V‖ < ε → ∀ v : NormalSection Γ,
      (∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V j q) →
      ∀ θ : Γ, ∃ U : sphericalNormalFiber Γ θ ≃ₗᵢ[ℝ]
          sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v θ),
        ∀ x : sphericalNormalFiber Γ θ, (U x).val = linkPolarNormalTransportAt v θ x.val := by
  obtain ⟨ε, hε, hgap⟩ := C.exists_normalProjectionGap_on_chart_cover (α := α) hsphere
  exact ⟨ε, hε, fun V hV v hv θ => exists_linkPolarNormalTransportAt_isometry v θ (hgap V hV v hv θ)⟩

end
end Schauder.Analyticity
