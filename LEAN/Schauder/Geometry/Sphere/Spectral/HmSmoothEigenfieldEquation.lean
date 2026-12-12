import Schauder.Geometry.Sphere.Spectral.HmSmoothEigenjetRealization
import Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm
import Schauder.Geometry.Sphere.Jacobi.HmRepresentedAngularChartEquation
import Schauder.Geometry.Sphere.Jacobi.HmSmoothAngularTrace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! A smooth high eigenjet satisfies the angular eigen-equation at every
point of every sphere chart. -/

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff InnerProductSpace Manifold

open private Schauder.integral_compactJet_cells
  from Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
open private Schauder.hm_poly_density_continuous_of_chart_smooth
  from Schauder.Geometry.Sphere.Spectral.HmProjectedPolynomialValueJetDensity
open private Schauder.hm_rotatedGradient_lower_rep Schauder.hm_rotatedGradient_scale_rep
  from Schauder.Geometry.Sphere.Spectral.HmHighRotatedGradientEigenjetRealization

/-- Equality on all integration cells determines a continuous sphere field. -/
theorem eq_of_continuous_hm_fields_ae_eq_on_cells (P : LinkAtlas 2 hmSphere)
    {F G : hmSphere → Vec 3} (hF : Continuous F) (hG : Continuous G)
    (hCell : ∀ i : Fin P.count, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      p ∈ P.integrationCell i → F (P.param i p) = G (P.param i p)) : F = G := by
  let : CompactSpace hmSphere := isCompact_iff_compactSpace.mp P.compact_link
  let := P.chartedSpace
  let := P.isManifold
  let : RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
    ⟨P.inducedMetric.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
    (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
  let : IsFiniteMeasure P.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  let : P.riemannianVolume.IsOpenPosMeasure := by
    change (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere).IsOpenPosMeasure
    infer_instance
  let f (θ : hmSphere) := ‖F θ - G θ‖ ^ 2
  have hf : Integrable f P.riemannianVolume :=
    ((hF.sub hG).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hIntegral : ∫ θ, f θ ∂P.riemannianVolume = 0 := by
    rw [Schauder.integral_compactJet_cells P f hf]
    refine Finset.sum_eq_zero fun i _ => ?_
    let S := P.integrationCell i
    have hS : MeasurableSet S := P.measurableSet_integrationCell i
    rw [P.setIntegral_riemannianVolume_param_image hS (fun _ hp => hp.1)]
    have hz : (fun p => Real.sqrt (linkChartMetric (P.param i) p).det * f (P.param i p))
        =ᵐ[(volume : Measure (Vec 2)).restrict S] 0 := by
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (μ := volume) (s := S) (hCell i)]
        with p hp he
      simp only [f, he hp, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        Pi.zero_apply]
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero]
  have hfEq := (integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg ‖F θ - G θ‖) hf).mp hIntegral
  have hEq : F =ᵐ[P.riemannianVolume] G := by
    filter_upwards [hfEq] with θ hθ
    change ‖F θ - G θ‖ ^ 2 = 0 at hθ
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hθ))
  exact Measure.eq_of_ae_eq hEq hF hG

/-- The genuine graph of a represented smooth eigenjet yields the usual
pointwise eigenvalue equation for its unweighted field. -/
theorem hm_chart_eigenfield_eq_of_represented_eigenjet
    (P : LinkAtlas 2 hmSphere) {μ : ℝ} {u : HmSobolev P 2} {b : HmSobolev P 0}
    (U : hmSphere → Vec 3) (htan : ∀ θ, ⟪U θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => U ((P.param i) p)) (P.param i).source)
    (hrep : ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (u.val t) p = hmWeightedJet P U t p)
    (hLower : hmLowerJet P (Nat.zero_le 2) u.val = b.val)
    (hGraph : has_hm_angular_image P (s := 0) u (μ • b)) :
    ∀ i p, p ∈ (P.param i).source → μ • U ((P.param i) p) =
      -(∑ I : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
        hmChartJet (P.param i) U 2 p I) - U ((P.param i) p) := by
  obtain ⟨V, _, hVs, hChart⟩ := P.exists_hmSmoothAngularTrace U htan hsmooth
  have hValue : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (b.val t) p = hmWeightedJet P U t p := by
    rw [← hLower]
    exact Schauder.hm_rotatedGradient_lower_rep P u.val U hrep
  have hGraphRep := Schauder.hm_rotatedGradient_scale_rep P b.val U μ hValue
  have hCell := (has_hm_angular_image_iff_represented_chart_equation P u (μ • b)
    U (fun θ => μ • U θ) hrep hGraphRep).mp hGraph
  have hUcont := Schauder.hm_poly_density_continuous_of_chart_smooth P U hsmooth
  have hVcont := Schauder.hm_poly_density_continuous_of_chart_smooth P V hVs
  have hEq : (fun θ => μ • U θ) = V := by
    apply eq_of_continuous_hm_fields_ae_eq_on_cells P (hUcont.const_smul μ) hVcont
    intro i
    filter_upwards [hCell i] with p hp hpCell
    exact (hp hpCell).trans (hChart i p hpCell.1).symm
  intro i p hp
  exact (congrFun hEq (P.param i p)).trans (hChart i p hp)

end Schauder
