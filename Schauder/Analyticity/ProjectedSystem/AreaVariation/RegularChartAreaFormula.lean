import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaLocalization
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaJacobianBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Nonlinear area formula for an injective regular Euclidean parametrization -/

namespace Schauder.Analyticity

open Set Metric MeasureTheory
open scoped Topology ENNReal

variable {N D : ℕ} {Ω : Set (Vec N)} {f : Vec N → Vec D}

/-- An injective immersion on an open Euclidean chart carries the Gram
Jacobian density to normalized Hausdorff area on every Borel part of the chart. -/
theorem hausdorffArea_image_eq_withDensity_regularChartJacobian (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hi : InjOn f Ω)
    (hrank : ∀ p ∈ Ω, Function.Injective (fderiv ℝ f p))
    {B : Set (Vec N)} (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) :
    hausdorffArea N (f '' B) =
      (volume.withDensity (fun x => ENNReal.ofReal (regularChartJacobian (fderiv ℝ f x)))) B := by
  let F := Ω.domRestrict f
  let μ := (((hausdorffArea N : Measure (Vec D)).comap F).map (Subtype.val : Ω → Vec N))
  let J := fun x => regularChartJacobian (fderiv ℝ f x)
  have hF : MeasurableEmbedding F := hf.continuousOn.measurableEmbedding hΩ.measurableSet hi
  have hμ (S : Set (Vec N)) (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) :
      μ S = hausdorffArea N (f '' S) := by
    rw [show μ S = _ from Measure.map_apply measurable_subtype_coe hS, hF.comap_apply]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hSΩ hx⟩,hx,rfl⟩
  have hdens : ContinuousOn J Ω := continuous_regularChartJacobian.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl)
  have hrestr : μ.restrict Ω = (volume.withDensity (fun x => ENNReal.ofReal (J x))).restrict Ω := by
    apply restrict_eq_withDensity_of_local_frozenComparison_pow N hΩ hdens
      (fun p hp => regularChartJacobian_pos _ (hrank p hp))
    intro p hp c hc
    obtain ⟨r,hr,hcompare⟩ := exists_ball_hausdorffArea_image_jacobian_bounds f
      ((hf p hp).contDiffAt (hΩ.mem_nhds hp)) (hrank p hp) c hc
    refine ⟨ball p r ∩ Ω, Filter.inter_mem (ball_mem_nhds p hr) (hΩ.mem_nhds hp),?_⟩
    intro T hT hTU
    rw [hμ T hT (hTU.trans inter_subset_right)]
    exact hcompare T (hTU.trans inter_subset_left)
  have h := congrArg (fun ν : Measure (Vec N) => ν B) hrestr
  simpa only [Measure.restrict_apply hB, inter_eq_left.mpr hBΩ, hμ B hB hBΩ, J] using h

/-- Integral form of the area formula, in arbitrary ambient codimension. -/
theorem hausdorffArea_image_eq_lintegral_regularChartJacobian (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hi : InjOn f Ω)
    (hrank : ∀ p ∈ Ω, Function.Injective (fderiv ℝ f p))
    {B : Set (Vec N)} (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) :
    hausdorffArea N (f '' B) =
      ∫⁻ x in B, ENNReal.ofReal (regularChartJacobian (fderiv ℝ f x)) ∂volume := by
  rw [hausdorffArea_image_eq_withDensity_regularChartJacobian hΩ hf hi hrank hB hBΩ,
    withDensity_apply _ hB]

end Schauder.Analyticity
