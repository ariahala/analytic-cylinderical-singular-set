import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelRegularDensity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # The model weight is carried by positive-radius regular points -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ENNReal NNReal

variable {d n k : ℕ} {Γ : Set (Vec d)}

/-- In the dimension of the model cylinder, its spine has zero Hausdorff area. -/
theorem hausdorffArea_modelSpine_eq_zero (hk : 0 < k) :
    hausdorffArea (k+n) {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} = 0 := by
  let F : Vec n →L[ℝ] Vec (d+n) := (splitCoords d n).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Vec d) (Vec n))
  have hrange : range F = {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change ((splitCoords d n) ((splitCoords d n).symm (0,y))).1 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · intro hx
      refine ⟨((splitCoords d n) x).2, (splitCoords d n).injective ?_⟩
      change (splitCoords d n) ((splitCoords d n).symm (0,((splitCoords d n) x).2)) =
        (splitCoords d n) x
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext hx.symm rfl
  have hdim := F.differentiable.dimH_range_le
  rw [hrange, show Module.finrank ℝ (Vec n) = n by simp [Vec]] at hdim
  have hlt : dimH {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} < (↑(k+n) : ℝ≥0∞) :=
    hdim.trans_lt (by exact_mod_cast (show n < k+n by omega))
  have hzero : (μH[((k+n : ℕ) : ℝ)] : Measure (Vec (d+n)))
      {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := (k+n : ℕ))
    simpa only [ENNReal.coe_natCast] using hlt
  simp only [hausdorffArea, smul_apply, hzero, smul_zero]

/-- The spatial model weight vanishes on the spine. -/
theorem weight_modelCylinder_spine_eq_zero (hk : 0 < k)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    weight (surfaceVarifold (k+n) (modelCylinder Γ n))
      {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} = 0 := by
  have hClosed : IsClosed (modelCylinder Γ n) :=
    ((isClosed_radialCone_of_compact hΓ hsphere).prod isClosed_univ).preimage
      (splitCoords d n).continuous
  have hSpine : MeasurableSet {x : Vec (d+n) | ((splitCoords d n) x).1 = 0} :=
    (isClosed_eq (splitCoords d n).continuous.fst continuous_const).measurableSet
  rw [weight_surfaceVarifold_of_aemeasurable _ _
    (aemeasurable_tangentProjection_restrict_regularSet _ hClosed), Measure.restrict_apply hSpine]
  exact measure_mono_null inter_subset_left (hausdorffArea_modelSpine_eq_zero hk)

/-- Positive-radius regular points form a measurable carrier of the model
weight, and every point of the carrier has density one. -/
theorem modelCylinder_regularPositiveRadius_carrier (hk : 0 < k)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    let μ := weight (surfaceVarifold (k+n) (modelCylinder Γ n))
    let R := {x : Vec (d+n) | x ∈ regularSet (k+n) (modelCylinder Γ n) ∧
      0 < ‖((splitCoords d n) x).1‖}
    MeasurableSet R ∧ (∀ᵐ x ∂μ, x ∈ R) ∧ ∀ x ∈ R, HasAreaDensity (k+n) μ x 1 := by
  intro μ R
  have hClosed : IsClosed (modelCylinder Γ n) :=
    ((isClosed_radialCone_of_compact hΓ hsphere).prod isClosed_univ).preimage
      (splitCoords d n).continuous
  have hReg : MeasurableSet (regularSet (k+n) (modelCylinder Γ n)) :=
    measurableSet_regularSet _ hClosed.measurableSet
  have hPos : MeasurableSet {x : Vec (d+n) | 0 < ‖((splitCoords d n) x).1‖} :=
    (isOpen_lt continuous_const (splitCoords d n).continuous.fst.norm).measurableSet
  have hAEreg : ∀ᵐ x ∂μ, x ∈ regularSet (k+n) (modelCylinder Γ n) := by
    dsimp only [μ]
    rw [weight_surfaceVarifold_of_aemeasurable _ _
      (aemeasurable_tangentProjection_restrict_regularSet _ hClosed)]
    exact ae_restrict_mem hReg
  have hAEpos : ∀ᵐ x ∂μ, ((splitCoords d n) x).1 ≠ 0 := by
    apply ae_iff.mpr
    simpa only [ne_eq, not_not] using weight_modelCylinder_spine_eq_zero hk hΓ hsphere (n := n)
  refine ⟨hReg.inter hPos, ?_, fun x hx => hasAreaDensity_one_of_mem_regularSet_modelCylinder hΓ hsphere hx.1⟩
  filter_upwards [hAEreg, hAEpos] with x hx hne
  exact ⟨hx, norm_pos_iff.mpr hne⟩

end Schauder.Analyticity
