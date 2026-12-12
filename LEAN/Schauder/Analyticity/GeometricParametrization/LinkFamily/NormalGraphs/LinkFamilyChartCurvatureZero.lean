import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderChartCoverGeometry
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces

/-! # Vanishing of spherical graph curvature on compact chart cores -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

/-- The normal projector of the normalized chart is uniformly close to that of the base
on a compact core when the value and differential of the height are small there. -/
private theorem exists_normalProjection_gap_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ > (0 : ℝ), ∀ (v : NormalSection Γ) (p : Vec l), p ∈ K →
      let u := fun q => (v (A.param i q)).val
      let x := fun q => (linkNormalGraphChart A v i q).val
      DifferentiableAt ℝ u p → ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
        ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
          (sphericalChartRadialDifferential l d (x p, fderiv ℝ x p)).rangeᗮ.starProjection‖ < 1 := by
  let f := fun q => (A.param i q).val
  let J := fun p => (f p, fderiv ℝ f p)
  let N := fun y : Vec d => ‖y‖⁻¹ • y
  let B := fun z : Vec d × (Vec l →L[ℝ] Vec d) => (N z.1, (fderiv ℝ N z.1).comp z.2)
  let P := fun z => (sphericalChartRadialDifferential l d z).rangeᗮ.starProjection
  have hf (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 2 f p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsub hp))
  have hN (p : Vec l) : ContDiffAt ℝ 2 N (f p) :=
    (analyticAt_sphericalNormalization (hsphere (A.param i p))).contDiffAt
  have hNf : N ∘ f = f := by
    funext p
    change ‖(A.param i p).val‖⁻¹ • (A.param i p).val = _
    rw [hsphere, inv_one, one_smul]
  have hfix (p : Vec l) (hp : p ∈ K) : B (J p) = J p := by
    refine Prod.ext (congrFun hNf p) ?_
    have h := (((hN p).differentiableAt (by decide)).hasFDerivAt.comp p
      ((hf p hp).differentiableAt (by decide)).hasFDerivAt).fderiv
    rwa [hNf, eq_comm] at h
  have hJ : ContinuousOn J K := fun p hp => ((hf p hp).continuousAt.prodMk
    ((hf p hp).fderiv_right (m := 1) (by decide)).continuousAt).continuousWithinAt
  have hPB : ∀ z ∈ J '' K, ContinuousAt (P ∘ B) z := by
    rintro _ ⟨p, hp, rfl⟩
    have hfst : ContinuousAt (Prod.fst : Vec d × (Vec l →L[ℝ] Vec d) → Vec d) (J p) :=
      continuousAt_fst
    have hB : ContinuousAt B (J p) := ((hN p).continuousAt.comp_of_eq hfst rfl).prodMk
      ((((hN p).fderiv_right (m := 1) (by decide)).continuousAt.comp_of_eq hfst rfl).clm_comp
        continuousAt_snd)
    apply ContinuousAt.comp _ hB
    rw [hfix p hp]
    exact (analyticAt_sphericalChartNormalProjection (f p) (fderiv ℝ f p) (hsphere _)
      (A.regular_param i p (hsub hp)) (A.inner_chartDerivative_radial_eq_zero hsphere (hsub hp))).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    ((hK.image_of_continuousOn hJ).uniformContinuousAt_of_continuousAt (P ∘ B) hPB
      (Metric.dist_mem_uniformity zero_lt_one))
  refine ⟨δ, hδ, ?_⟩
  intro v p hp u x hd hu hDu
  let Z := (f p + u p, fderiv ℝ f p + fderiv ℝ u p)
  have hclose : dist (J p) Z < δ := by
    change dist (f p, fderiv ℝ f p) (f p + u p, fderiv ℝ f p + fderiv ℝ u p) < δ
    rw [Prod.dist_eq, max_lt_iff]
    simpa only [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] using And.intro hu hDu
  have hne : f p + u p ≠ 0 := by
    intro hz
    have hunit := Metric.mem_sphere.mp (linkDirection_mem_sphere v (A.param i p) (hsphere _))
    change dist (‖f p + u p‖⁻¹ • (f p + u p)) 0 = 1 at hunit
    simp [hz] at hunit
  have hNZ : DifferentiableAt ℝ N (f p + u p) :=
    ((differentiableAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul differentiableAt_id
  have hBZ : B Z = (x p, fderiv ℝ x p) := Prod.ext rfl
    (hNZ.hasFDerivAt.comp p (((hf p hp).differentiableAt (by decide)).hasFDerivAt.add hd.hasFDerivAt)).fderiv.symm
  have he := h hclose (mem_image_of_mem J hp)
  change dist (P (B (J p))) (P (B Z)) < 1 at he
  rw [hfix p hp, hBZ, dist_eq_norm] at he
  rwa [sphericalNormalFiber_eq_orthogonal_radialChartDerivative A (hsub hp)]

/-- A single Hölder height bound makes the fixed-normal curvature equation equivalent
to vanishing of the moving spherical mean curvature on every chart core. -/
theorem exists_projectedLinkMeanCurvatureInChart_eq_zero_iff_on_chart_cover
    (A : LinkAtlas l Γ) (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ ε > (0 : ℝ), ∀ (V : LinkHolderChartHeights C α), ‖V‖ < ε → ∀ v : NormalSection Γ,
      (∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V j q) →
      ∀ (j) (p : C.curvatureChartCore j),
        projectedLinkMeanCurvatureInChart A v (C.index j) p = 0 ↔
          sphericalChartMeanCurvature (linkNormalGraphChart A v (C.index j)) p = 0 := by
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
  intro V hV v hv j p
  obtain ⟨hVr, hVδ⟩ := hball V (mem_ball_zero_iff.mpr hV)
  obtain ⟨he, hg⟩ := hreg V hVr v hv
  let u := fun q => (v (A.param (C.index j) q)).val
  let q : C.heightChartOpens j := ⟨p.val, hcore j p.property⟩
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
  apply projectedLinkMeanCurvatureInChart_eq_zero_iff_of_projection_gap
  rw [sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
    A v (hsource j p.property) he (hg j p).1 (hg j p).2]
  exact hgap j v p p.property hd (hval.trans_lt hj) (hD.trans_lt hj)

end

end Schauder.Analyticity
