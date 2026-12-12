import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelPhysicalVelocityEnergy
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelWeightedFrameStationarity
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelJacobiEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated second variation of the actual Simon model slice -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace
open private sum_chartCellIntegral_eq_integral integrable_continuous_link from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
open private integrableOn_weighted_chartPullback from Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy

noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- The ordered cell sum uses the link's own Riemannian density. -/
private def integratedAreaCells (A : LinkAtlas l Γ) (L : Fin A.count → Vec l → ℝ) : ℝ :=
  ∑ i, ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det * L i x
    ∂(volume : Measure (Vec l))

omit [CompactSpace Γ] in
private theorem integratedAreaCells_sub (A : LinkAtlas l Γ) (L M T : Fin A.count → Vec l → ℝ)
    (R B : Γ → ℝ) (hR : Continuous R) (hB : Continuous B) (c : ℝ)
    (hT : ∀ i x, x ∈ (A.param i).source → T i x = B (A.param i x))
    (he : ∀ i x, x ∈ (A.param i).source → L i x = M i x + (R (A.param i x) + c * T i x))
    (hi : ∀ i, IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det * L i x)
      (A.integrationCell i) (volume : Measure (Vec l))) :
    integratedAreaCells A L - integratedAreaCells A M =
      (∫ θ, R θ ∂A.riemannianVolume) + c * integratedAreaCells A T := by
  let g (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param i) x).det
  let cell (i : Fin A.count) (f : Vec l → ℝ) := ∫ x in A.integrationCell i, g i x * f x
  have hcell (i) : cell i (L i) - cell i (M i) =
      cell i (fun x => R (A.param i x)) + c * cell i (T i) := by
    have hRi := integrableOn_weighted_chartPullback A i R hR
    have hBi := integrableOn_weighted_chartPullback A i B hB
    have hti : cell i (T i) = cell i (fun x => B (A.param i x)) :=
      setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx =>
        congrArg (g i x * ·) (hT i x hx.1)
    have hm : cell i (M i) = cell i (L i) -
        (cell i (fun x => R (A.param i x)) + c * cell i (fun x => B (A.param i x))) := by
      dsimp only [cell]
      rw [← integral_const_mul, ← integral_add hRi (hBi.const_mul c),
        ← integral_sub (f := fun x => g i x * L i x)
          (g := fun x => g i x * R (A.param i x) + c * (g i x * B (A.param i x)))
          (hi i) (hRi.add (hBi.const_mul c))]
      apply setIntegral_congr_fun (A.measurableSet_integrationCell i)
      intro x hx
      change g i x * M i x = g i x * L i x - (g i x * R (A.param i x) + c * (g i x * B (A.param i x)))
      rw [he i x hx.1,hT i x hx.1]
      ring
    rw [hm,hti]
    ring
  change (∑ i, cell i (L i)) - (∑ i, cell i (M i)) = _ + c * ∑ i, cell i (T i)
  rw [← Finset.sum_sub_distrib]
  simp_rw [hcell]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg (· + c * ∑ i, cell i (T i))
    (sum_chartCellIntegral_eq_integral A (integrable_continuous_link A hR))

private theorem eq_integral_of_slice_sub (L M : Point n → ℝ) (Ω : Set (Vec n))
    (hL : IntegrableOn L (Ioi 0 ×ˢ Ω)) (hM : IntegrableOn M (Ioi 0 ×ˢ Ω))
    (h : ∀ y, (∫ r in Ioi (0:ℝ), L (r,y) - M (r,y)) = 0) :
    (∫ p in Ioi (0:ℝ) ×ˢ Ω, L p) = ∫ p in Ioi (0:ℝ) ×ˢ Ω, M p := by
  apply sub_eq_zero.mp
  rw [← integral_sub hL hM]
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure (Vec n)).restrict Ω
  have he : (volume : Measure (Point n)).restrict (Ioi 0 ×ˢ Ω) = μ.prod ν := (Measure.prod_restrict ..).symm
  have hi : Integrable (fun p => L p - M p) (μ.prod ν) := he ▸ hL.sub hM
  rw [he,integral_prod_symm _ hi]
  simp only [μ,h]
  exact integral_zero _ _

/-- Link-integrated Hessian of the relative Gram area, with the radial area
weight of the model cone. The two derivatives in the integrand act on the
nonlinear time-dependent frame itself. -/
def simonWeightedDisplacedAreaHessian (A : LinkAtlas l Γ) (k : ℕ)
    (D : ℝ → Point n → Γ → Vec d) (p : Point n) : ℝ :=
  p.1^(k-1) * ∑ i, ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det *
    simonModelDisplacedAreaHessian A D p i x ∂(volume : Measure (Vec l))

/-- The horizontal acceleration of the parametrization along its original
time parameter, regarded as a continuous field on the compact link. -/
def simonContinuousDisplacementAcceleration (D : ℝ → Point n → Γ → Vec d)
    (hc : ∀ p, Continuous (fun θ => deriv (deriv (fun t => D t p θ)) 0)) (p : Point n) : C(Γ,Vec d) :=
  ⟨_,hc p⟩

/-- Spatial and time regularity and positive compact support for the
acceleration of a displacement. All derivatives refer to this same family. -/
structure SimonModelDisplacementRegularity (A : LinkAtlas l Γ) (D : ℝ → Point n → Γ → Vec d) : Prop where
  base : ∀ p : Point n, 0 < p.1 → ∀ (i : Fin A.count) (x : Vec l), x ∈ (A.param i).source →
    ContDiffAt ℝ 3 (fun z : ℝ × Point n => D z.1 z.2 (A.param i x)) (0,p)
  angular : ∀ p : Point n, 0 < p.1 → ∀ (i : Fin A.count) (x : Vec l), x ∈ (A.param i).source →
    ContDiffAt ℝ 3 (fun z : ℝ × Vec l => D z.1 p (A.param i z.2)) (0,x)
  acceleration_continuous : ∀ p, Continuous (fun θ => deriv (deriv (fun t => D t p θ)) 0)
  acceleration_base : ContDiff ℝ 1 (simonContinuousDisplacementAcceleration D acceleration_continuous)
  acceleration_compact : HasCompactSupport (simonContinuousDisplacementAcceleration D acceleration_continuous)
  acceleration_support : ∀ p ∈ tsupport (simonContinuousDisplacementAcceleration D acceleration_continuous), 0 < p.1
  acceleration_angular : letI := A.chartedSpace
    ∀ p, ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 (simonContinuousDisplacementAcceleration D acceleration_continuous p)

/-- Before radial integration the discrepancy between the actual Gram Hessian
and the normal index is the first variation of the acceleration. -/
theorem HasSimonGaugeModelGeometry.weightedDisplacedAreaHessian_sub_normalIndex
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    (hh : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (h p)))
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hHd : Differentiable ℝ H)
    (hreg : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H))
    (hcell : ∀ p : Point n, 0 < p.1 → ∀ i : Fin A.count, IntegrableOn (fun x =>
      Real.sqrt (linkChartMetric (A.param i) x).det *
        simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v a b H) p i x)
      (A.integrationCell i) (volume : Measure (Vec l)))
    (r : ℝ) (y : Vec n) (hr : 0 < r) :
    let D := simonModelSliceDisplacement v a b H
    let X := simonContinuousDisplacementAcceleration D hreg.acceleration_continuous
    simonWeightedDisplacedAreaHessian A k D (r,y) - simonConeNormalIndexDensity A hs a b h (r,y) =
      r^l * (∫ θ : Γ, ⟪θ.val,deriv (fun s => X (s,y) θ) r⟫_ℝ ∂A.riemannianVolume) +
      r^(l-1) * ∑ i : Fin A.count, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det * modelLinkFrameAccelerationTrace A (X (r,y)) i x
        ∂(volume : Measure (Vec l)) := by
  intro D X
  let V := simonModelPhysicalVelocity a b H v
  let I := simonConeNormalIndexDensity A hs a b h
  let Xy (r : ℝ) := X (r,y)
  have hy : ContDiff ℝ 1 Xy := hreg.acceleration_base.comp (contDiff_id.prodMk contDiff_const)
  let p : Point n := (r,y)
  have hp : 0 < p.1 := hr
  let W := simonModelDividedNormalSection A hs (b p) (h p) p.1
  let M := simonModelMixedGramHessian A (fun θ => fderiv ℝ (fun z => V z θ) p) W
  let T := modelLinkFrameAccelerationTrace A (X p)
  let R (θ : Γ) := ⟪θ.val,deriv (fun s => Xy s θ) r⟫_ℝ
  have hX := (hreg.acceleration_base.differentiable one_ne_zero p).hasFDerivAt
  have hdX (θ : Γ) : deriv (fun s => Xy s θ) r =
      dirDeriv (radialDir n) (fun z => X z θ) p := by
    let ev := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d)
    have he := ev.hasFDerivAt.comp p hX
    exact ((he.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))).deriv).trans
      (congrArg (fun F : Point n →L[ℝ] Vec d => F (radialDir n)) he.fderiv.symm)
  have hR : Continuous R := by
    have he (θ : Γ) : deriv (fun s => Xy s θ) r = deriv Xy r θ :=
      ((ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivAt r
        ((hy.differentiable one_ne_zero r).hasDerivAt)).deriv
    exact (continuous_subtype_val.inner (deriv Xy r).continuous).congr fun θ => congrArg (inner ℝ θ.val) (he θ).symm
  obtain ⟨B,hB,hT⟩ := exists_continuous_modelLinkFrameAccelerationTrace A (X p) (hreg.acceleration_angular p)
  have hsplit : integratedAreaCells A (simonModelDisplacedAreaHessian A D p) - integratedAreaCells A M =
      (∫ θ, R θ ∂A.riemannianVolume) + r⁻¹ * integratedAreaCells A T := by
    apply integratedAreaCells_sub A _ M T R B hR hB r⁻¹ hT _ (hcell p hp)
    intro i x hx
    change simonModelDisplacedAreaHessian A D p i x = M i x + (⟪(A.param i x).val,
      deriv (fun s => Xy s (A.param i x)) r⟫_ℝ + r⁻¹ * T i x)
    rw [hdX]
    exact hg.simonModelDisplacedAreaHessian_eq hU h₀ hv a b H h hH p hp i hx
      (hreg.base p hp i x hx) (hreg.angular p hp i x hx)
  have hm : p.1^(k-1) * integratedAreaCells A M = I p :=
    hg.weighted_mixedGramHessian_eq_normalIndex hU h₀ hv hmin hk a b H h hH hh p hp
      (ha p) (hb.differentiable one_ne_zero p) (hHd p)
  change r^(k-1) * integratedAreaCells A (simonModelDisplacedAreaHessian A D p) - I p =
    r^l * (∫ θ, R θ ∂A.riemannianVolume) + r^(l-1) * integratedAreaCells A T
  rw [← hm]
  change r^(k-1) * _ - r^(k-1) * _ = _
  rw [← mul_sub,hsplit,show k-1 = l by omega,mul_add,← mul_assoc]
  have hpow : r^l * r⁻¹ = r^(l-1) := by
    conv_lhs => rw [show l = (l-1)+1 by omega, pow_succ]
    rw [mul_assoc,mul_inv_cancel₀ (ne_of_gt (show 0 < r from hr)),mul_one]
  rw [hpow]

/-- The integral of the pointwise area second derivative of the genuine
simultaneous Simon variation splits into translation, degree-one, and high
normal energies. The acceleration arises from the same parametrization and
its integral vanishes by stationarity on the positive cone. -/
theorem HasSimonGaugeModelGeometry.integral_simonWeightedDisplacedAreaHessian
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    (hh : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (h p)))
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hsupp : ∀ p ∈ tsupport b, 0 < p.1) (hHd : Differentiable ℝ H)
    (hd : Differentiable ℝ (fun p => (smoothLinkSobolev A hs 0 (h p)).val)) (Ω : Set (Vec n))
    (hreg : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H))
    (hcell : ∀ p : Point n, 0 < p.1 → ∀ i : Fin A.count, IntegrableOn (fun x =>
      Real.sqrt (linkChartMetric (A.param i) x).det *
        simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v a b H) p i x)
      (A.integrationCell i) (volume : Measure (Vec l)))
    (harea : IntegrableOn (simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v a b H)) (Ioi 0 ×ˢ Ω))
    (hi : IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Ω))
    (hat : IntegrableOn (simonModelTranslationEnergyDensity A hs k a) (Ioi 0 ×ˢ Ω))
    (hhi : IntegrableOn (simonModelHighEnergyDensity A hs k h) (Ioi 0 ×ˢ Ω)) :
    (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v a b H) p) =
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelTranslationEnergyDensity A hs k a p) +
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) b p‖^2) +
      ∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelHighEnergyDensity A hs k h p := by
  let D := simonModelSliceDisplacement v a b H
  let X := simonContinuousDisplacementAcceleration D hreg.acceleration_continuous
  let L := simonWeightedDisplacedAreaHessian A k D
  let I := simonConeNormalIndexDensity A hs a b h
  refine Eq.trans (eq_integral_of_slice_sub L I Ω harea hi ?_)
    (integral_simonConeNormalIndexDensity A hs hmin hk a b h hh ha hb hc hsupp hd Ω hi hat hhi)
  intro y
  let Xy (r : ℝ) := X (r,y)
  have hy : ContDiff ℝ 1 Xy := hreg.acceleration_base.comp (contDiff_id.prodMk contDiff_const)
  have hsX (r) (hr : r ∈ tsupport Xy) : (r,y) ∈ tsupport X :=
    tsupport_comp_subset_preimage X (f := fun s : ℝ => (s,y)) (continuous_id.prodMk continuous_const) hr
  have hyc : HasCompactSupport Xy :=
    (hreg.acceleration_compact.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
      fun r hr => ⟨(r,y), hsX r hr,rfl⟩
  have hypos : tsupport Xy ⊆ Ioi 0 := fun r hr => hreg.acceleration_support _ (hsX r hr)
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
    (modelCone_integral_frame_acceleration A hmin hs Xy hy hyc hypos (fun r => hreg.acceleration_angular (r,y)))
  intro r hr
  exact hg.weightedDisplacedAreaHessian_sub_normalIndex hU h₀ hv hmin hk hkl a b H h hH hh ha hb hHd
    hreg hcell r y hr

end
end Schauder.Analyticity
