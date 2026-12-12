import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderFubini
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelConeStationarity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume

/-! # Vanishing translation moments on a constant minimal link -/

namespace Schauder.Analyticity

open Bundle MeasureTheory Metric Set TauCeti.Manifold
open scoped InnerProductSpace ContDiff Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem integral_minimalLink_coord_zero (B : LinkAtlas l Γ) (hB : is_minimal_spherical_link B)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (a : Fin d) :
    (∫ θ : Γ, θ.val a ∂B.riemannianVolume) = 0 := by
  let _ := B.chartedSpace
  let _ := B.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨B.inducedMetric.toRiemannianMetric⟩
  have he := modelLink_integral_gradient_position B hB hs a (fun _ => (1 : ℝ)) contMDiff_const
  simp only [mgradient_const,Pi.zero_apply,inner_zero_left,integral_zero,one_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hl.ne')

open private LinkAtlas.isFiniteMeasure_riemannianVolume from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- A constant minimal label gives zero first ambient moment on the actual finite-cover
cells, with the induced density of the deformed link. -/
theorem sum_translationMoment_constantMinimalLink (D : AnnularChartCover A)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hl : 0 < l) (w : Vec d) :
    (∑ i, ∫ x in simonPrecompactAngularCell D i,
      Real.sqrt (linkChartMetric ((deformedLinkAtlas A u hu).param (D.index i)) x).det *
        ⟪linkDirection u.val (A.param (D.index i) x), w⟫_ℝ) = 0 := by
  let M := momentCoverAtlas D
  let φ := linkDirection u.val
  let B := hu.2.2.choose
  have hB := hu.2.2.choose_spec
  let B' := deformedLinkAtlas A u hu
  let _ : CompactSpace (range φ) := isCompact_iff_compactSpace.mp B.compact_link
  let _ : IsFiniteMeasure B.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume B
  have hsB (θ : range φ) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hB.1.2.1 θ.property)
  let P : MvPolynomial (Fin d) ℝ := ∑ a, MvPolynomial.C (w a) * MvPolynomial.X a
  have hpoly (z : Vec d) : MvPolynomial.eval (fun j => z j) P = ⟪z,w⟫_ℝ := by
    simp [P,PiLp.inner_apply]
  have hzero : intrinsicLinkPolynomialMoment B P = 0 := by
    simp only [intrinsicLinkPolynomialMoment,hpoly,PiLp.inner_apply,Real.inner_apply]
    have hi (a : Fin d) : Integrable (fun z : range φ => z.val a * w a) B.riemannianVolume :=
      (((EuclideanSpace.proj a).continuous.comp continuous_subtype_val).mul_const (w a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun a _ => hi a)]
    simp only [integral_mul_const]
    apply Finset.sum_eq_zero
    intro a _
    exact mul_eq_zero_of_left (integral_minimalLink_coord_zero B hB.1 hsB hl a) (w a)
  have smooth (i : Fin M.count) (j : ℕ) : ContDiffOn ℝ j (fun y => φ (M.param i y)) (M.param i).source := by
    apply (B'.smooth_param (D.index i) j).mono
    intro x hx
    exact (deformedLinkAtlas_source A u hu (D.index i)).symm ▸ hx.1
  have rank (i : Fin M.count) (x : Vec l) (hx : x ∈ (M.param i).source) :
      Function.Injective (fderiv ℝ (fun y => φ (M.param i y)) x) := hu.2.1 (D.index i) x hx.1
  rw [intrinsicLinkPolynomialMoment_eq_embedded_chart_sum M φ B hu.1 smooth rank P] at hzero
  refine Eq.trans (Finset.sum_congr rfl fun i _ => setIntegral_congr_fun
    (measurableSet_simonPrecompactAngularCell D i) fun x _ => ?_) hzero
  change _ = MvPolynomial.eval (fun j => φ (M.param i x) j) P * _
  rw [hpoly,mul_comm]
  rfl

end
end Schauder.Analyticity
