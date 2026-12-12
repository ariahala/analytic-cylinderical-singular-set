import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularArea
import Schauder.Geometry.Link.Spectral.LinkTranslationClosedCone
import Mathlib.Analysis.Real.Cardinality

/-! # The spatial weight and sphere mass of Simon's model cylinder -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Pointwise

variable {D d n N : ℕ} {S : Set (Vec D)} {Γ : Set (Vec d)}

/-- Local finiteness of a regular surface varifold gives local finiteness of its
spatial weight because all its tangent projections lie in a fixed compact ball. -/
theorem isLocallyFiniteMeasure_weight_surfaceVarifold (hS : IsClosed S)
    [IsLocallyFiniteMeasure (surfaceVarifold N S)] :
    IsLocallyFiniteMeasure (weight (surfaceVarifold N S)) := by
  have hPlane : ∀ᵐ z ∂surfaceVarifold N S, z.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
    rw [surfaceVarifold]
    apply (ae_map_iff (aemeasurable_position_tangentProjection_restrict_regularSet N hS)
      (measurable_snd measurableSet_closedBall)).2
    apply Eventually.of_forall
    intro x
    rw [mem_closedBall, dist_zero_right]
    let P := Submodule.span ℝ (tangentConeAt ℝ S x)
    apply P.starProjection.opNorm_le_bound zero_le_one
    intro v
    simpa only [one_mul] using P.norm_starProjection_apply_le v
  let _ : IsFiniteMeasureOnCompacts (weight (surfaceVarifold N S)) :=
    ⟨fun K hK => by
      rw [weight, Measure.map_apply measurable_fst hK.isClosed.measurableSet]
      refine (measure_mono_ae ?_).trans_lt
        ((hK.prod (isCompact_closedBall (0 : PlaneMatrix D) 1)).measure_lt_top)
      filter_upwards [hPlane] with z hz
      exact fun hz₁ => ⟨hz₁, hz⟩⟩
  infer_instance

private theorem is_smooth_embedded_point_pos_smul
    (hS : ∀ t : ℝ, 0 < t → ∀ x ∈ S, t • x ∈ S)
    {t : ℝ} (ht : 0 < t) (x : S) (hx : is_smooth_embedded_point N x) :
    is_smooth_embedded_point N (⟨t • x.val, hS t ht _ x.property⟩ : S) := by
  let h : S ≃ₜ S :=
    { toFun := fun x => ⟨t • x.val, hS t ht _ x.property⟩
      invFun := fun x => ⟨t⁻¹ • x.val, hS t⁻¹ (inv_pos.mpr ht) _ x.property⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul₀ ht.ne' x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul₀ ht.ne' x.val)
      continuous_toFun := (continuous_subtype_val.const_smul t).subtype_mk _
      continuous_invFun := (continuous_subtype_val.const_smul t⁻¹).subtype_mk _ }
  obtain ⟨e, he, hSmooth, hDeriv⟩ := hx
  refine ⟨e.transHomeomorph h, ?_, fun i => (hSmooth i).const_smul t, ?_⟩
  · change h.symm (h x) ∈ e.target
    simpa using he
  · intro p hp
    have hdiff := ((hSmooth 1).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (t • fun q => (e q).val) p)
    rw [(hdiff.hasFDerivAt.const_smul t).fderiv]
    exact (smul_right_injective (Vec D) ht.ne').comp (hDeriv p hp)

private theorem pos_smul_regularSet
    (hS : ∀ t : ℝ, 0 < t → ∀ x ∈ S, t • x ∈ S) {t : ℝ} (ht : 0 < t) :
    t • regularSet N S = regularSet N S := by
  have hsmul {t : ℝ} (ht : 0 < t) {x : Vec D} (hx : x ∈ regularSet N S) :
      t • x ∈ regularSet N S := by
    obtain ⟨hxS, hx⟩ := hx
    exact ⟨hS t ht x hxS, is_smooth_embedded_point_pos_smul hS ht ⟨x, hxS⟩ hx⟩
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  exact ⟨fun hx => (smul_inv_smul₀ ht.ne' x) ▸ hsmul ht hx, hsmul (inv_pos.mpr ht)⟩

/-- The spatial weight of a locally finite dilation-invariant regular surface
does not charge the unit sphere about the vertex. -/
theorem weight_surfaceVarifold_unitSphere_eq_zero_of_pos_smul (hS : IsClosed S)
    (hsmul : ∀ t : ℝ, 0 < t → ∀ x ∈ S, t • x ∈ S)
    [IsLocallyFiniteMeasure (surfaceVarifold N S)] :
    weight (surfaceVarifold N S) (sphere (0 : Vec D) 1) = 0 := by
  let μ := weight (surfaceVarifold N S)
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_weight_surfaceVarifold hS
  have hμ : μ = (hausdorffArea N).restrict (regularSet N S) :=
    weight_surfaceVarifold_of_aemeasurable N S
      (aemeasurable_tangentProjection_restrict_regularSet N hS)
  have hScale (t : ℝ) (ht : 0 < t) :
      μ (sphere 0 t) = (↑(‖t‖₊ ^ (N : ℝ)) : ℝ≥0∞) * μ (sphere 0 1) := by
    rw [hμ, Measure.restrict_apply isClosed_sphere.measurableSet,
      Measure.restrict_apply isClosed_sphere.measurableSet]
    have hSet : t • (sphere (0 : Vec D) 1 ∩ regularSet N S) = sphere 0 t ∩ regularSet N S := by
      rw [smul_set_inter₀ ht.ne', pos_smul_regularSet hsmul ht, smul_sphere' ht.ne']
      simp [Real.norm_of_nonneg ht.le]
    rw [← hSet]
    simp only [hausdorffArea, smul_apply, Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg N) ht.ne',
      ENNReal.smul_def, smul_eq_mul, mul_left_comm]
  by_contra hOne
  have hCount : {t : ℝ | 0 < μ (sphere (0 : Vec D) t)}.Countable := by
    simpa only [sphere, dist_zero_right] using
      (Measure.countable_meas_level_set_pos (μ := μ) (g := fun x : Vec D => ‖x‖)
        continuous_norm.measurable)
  have hSub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | 0 < μ (sphere (0 : Vec D) t)} := by
    intro t ht
    change 0 < μ (sphere 0 t)
    rw [hScale t ht.1]
    exact ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.coe_pos.mpr (NNReal.rpow_pos (nnNorm_pos.mpr ht.1.ne')), pos_iff_ne_zero.mpr hOne⟩
  exact zero_lt_one.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hCount.mono hSub))

/-- A model-cylinder tangent has locally finite spatial weight and zero unit-sphere mass. -/
theorem modelCylinder_tangent_weight_locallyFinite_and_sphere_zero
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {M : VarifoldMeasure (d + n)} {p : Vec (d + n)}
    (hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M p) :
    IsLocallyFiniteMeasure (weight (surfaceVarifold N (modelCylinder Γ n))) ∧
      weight (surfaceVarifold N (modelCylinder Γ n)) (sphere (0 : Vec (d + n)) 1) = 0 := by
  let _ : IsLocallyFiniteMeasure (surfaceVarifold N (modelCylinder Γ n)) := hTan.1
  have hClosed : IsClosed (modelCylinder Γ n) :=
    ((isClosed_radialCone_of_compact hΓ hsphere).prod isClosed_univ).preimage
      (splitCoords d n).continuous
  have hSmul (t : ℝ) (ht : 0 < t) (x : Vec (d + n)) (hx : x ∈ modelCylinder Γ n) :
      t • x ∈ modelCylinder Γ n := by
    change splitCoords d n (t • x) ∈ radialCone Γ ×ˢ univ
    rw [map_smul]
    exact ⟨pos_smul_mem_radialCone hx.1 ht, mem_univ _⟩
  exact ⟨isLocallyFiniteMeasure_weight_surfaceVarifold hClosed,
    weight_surfaceVarifold_unitSphere_eq_zero_of_pos_smul hClosed hSmul⟩

end Schauder.Analyticity
