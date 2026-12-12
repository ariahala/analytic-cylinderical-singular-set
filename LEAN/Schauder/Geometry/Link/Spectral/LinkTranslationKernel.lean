import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry
import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! The kernel of the order-zero translation jet consists of common tangent vectors. -/

namespace Schauder

open Bundle Filter MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 850000 in
/-- The order-zero jet of a smooth normal field vanishes exactly when the
field vanishes at every point of the link. -/
theorem smoothLinkSobolev_zero_eq_zero_iff (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    (smoothLinkSobolev A hsphere 0 u).val = 0 ↔ ∀ θ : Γ, (u.val θ).val = 0 := by
  let v := (smoothLinkSobolev A hsphere 0 u).val
  let f (θ : Γ) := (u.val θ).val
  have hnorm : ‖v‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂A.riemannianVolume :=
    norm_sq_smoothLinkJet_zero A u v (ae_smoothLinkSobolev A hsphere u)
  constructor
  · intro h
    let _ := A.chartedSpace
    let _ := A.isManifold
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l) (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
    let _ : IsFiniteMeasure A.riemannianVolume := by
      change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
      infer_instance
    let _ : Measure.IsOpenPosMeasure A.riemannianVolume := by
      change Measure.IsOpenPosMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
      infer_instance
    have hc : Continuous f := (SmoothNormalSection.contMDiff_ambient A u).continuous
    have hInt : Integrable (fun θ => ‖f θ‖ ^ 2) A.riemannianVolume :=
      (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change v = 0 at h
    have hZero : (∫ θ, ‖f θ‖ ^ 2 ∂A.riemannianVolume) = 0 := by
      rw [← hnorm, h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hf : f =ᵐ[A.riemannianVolume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun θ => sq_nonneg ‖f θ‖) hInt).mp hZero] with θ hθ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hθ)
    exact congrFun (Measure.eq_of_ae_eq hf hc continuous_const)
  · intro h
    have hf : ∀ θ, f θ = 0 := h
    have hv : ‖v‖ ^ 2 = 0 := by
      simpa only [hf, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] using hnorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- A translation has zero order-zero jet exactly when its normal projection
vanishes at each link point. -/
theorem linkTranslationJetLinear_eq_zero_iff_normalProjection_eq_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) :
    linkTranslationJetLinear A hsphere c = 0 ↔
      ∀ θ : Γ, (sphericalNormalFiber Γ θ).starProjection c = 0 :=
  smoothLinkSobolev_zero_eq_zero_iff A hsphere (linkTranslationSection A hsphere c)

/-- A translation belongs to the kernel precisely when it lies in the
radial-tangent space at every angle. -/
theorem linkTranslationJetLinear_eq_zero_iff_mem_radial_tangent
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) :
    linkTranslationJetLinear A hsphere c = 0 ↔
      ∀ θ : Γ, c ∈ (ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ := by
  simp only [linkTranslationJetLinear_eq_zero_iff_normalProjection_eq_zero,
    Submodule.starProjection_apply_eq_zero_iff, sphericalNormalFiber_eq_orthogonal_radial_tangent,
    Submodule.orthogonal_orthogonal]

/-- Injectivity of the translation jet is equivalent to triviality of the
intersection of all radial-tangent spaces. -/
theorem linkTranslationJetLinear_injective_iff (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (linkTranslationJetLinear A hsphere) ↔
      ∀ c : Vec d, (∀ θ : Γ, c ∈ (ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ) → c = 0 := by
  rw [injective_iff_map_eq_zero]
  simp only [linkTranslationJetLinear_eq_zero_iff_mem_radial_tangent]

/-- A translation in the jet kernel is in the image of the radial-angular
differential at every positive radius in every regular angular chart. -/
theorem exists_radial_chart_velocity_of_linkTranslationJetLinear_eq_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d)
    (hc : linkTranslationJetLinear A hsphere c = 0)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) {r : ℝ} (hr : 0 < r) :
    ∃ (a : ℝ) (v : Vec l), c = a • (A.param i p).val +
      r • fderiv ℝ (fun q => (A.param i q).val) p v := by
  have h := (linkTranslationJetLinear_eq_zero_iff_mem_radial_tangent A hsphere c).mp hc (A.param i p)
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [A.linkTangentFiber_eq_range_chartDerivative hp] at hz
  obtain ⟨v, rfl⟩ := hz
  refine ⟨a, r⁻¹ • v, ?_⟩
  rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rfl

end Schauder
