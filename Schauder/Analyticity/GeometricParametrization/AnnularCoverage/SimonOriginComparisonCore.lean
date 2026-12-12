import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusRegular
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelRegularDensity

/-! # A compact regular core in the fixed origin cylinder -/

namespace Schauder.Analyticity

open Metric Set

open private mem_regularSet_cylinderAt_of_transverse_regular from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusRegular

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- The fixed comparison region, separated from the model spine and well
inside the ambient unit ball. -/
def simonOriginComparisonCore (Γ : Set (Vec d)) (n : ℕ) : Set (Vec (d+n)) :=
  {x ∈ modelCylinder Γ n | 1/32 ≤ ‖((splitCoords d n) x).1‖ ∧
      ‖((splitCoords d n) x).1‖ ≤ 1/2 ∧ ‖((splitCoords d n) x).2‖ ≤ 1/2}

theorem simonOriginComparisonCore_subset_ball :
    simonOriginComparisonCore Γ n ⊆ ball (0 : Vec (d+n)) 1 := by
  intro x hx
  have h := norm_sq_splitCoords_symm ((splitCoords d n) x)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have h₁ := (sq_le_sq₀ (norm_nonneg ((splitCoords d n) x).1) (by norm_num)).mpr hx.2.2.1
  have h₂ := (sq_le_sq₀ (norm_nonneg ((splitCoords d n) x).2) (by norm_num)).mpr hx.2.2.2
  apply mem_ball_zero_iff.mpr
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  nlinarith only [h, h₁, h₂]

theorem isCompact_simonOriginComparisonCore
    (hΓ : IsCompact Γ) (hs : ∀ a : Γ, ‖a.val‖ = 1) :
    IsCompact (simonOriginComparisonCore Γ n) := by
  have hModel : IsClosed (modelCylinder Γ n) :=
    ((isClosed_radialCone_of_compact hΓ hs).prod isClosed_univ).preimage
      (splitCoords d n).continuous
  have hx := (splitCoords d n).continuous.fst.norm
  have hy := (splitCoords d n).continuous.snd.norm
  have hClosed : IsClosed (simonOriginComparisonCore Γ n) :=
    hModel.inter ((isClosed_le continuous_const hx).inter
      ((isClosed_le hx continuous_const).inter (isClosed_le hy continuous_const)))
  exact (isCompact_closedBall (0 : Vec (d+n)) 1).of_isClosed_subset hClosed
    (simonOriginComparisonCore_subset_ball.trans ball_subset_closedBall)

private theorem SimonData.regularSet_modelCylinder_of_transverse_ne_zero
    (h : SimonData chart M Φ b σ τ C ε bounds) (hk : k = l+1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) {x : Vec (d+n)} (hx : x ∈ modelCylinder Γ n)
    (hne : ((splitCoords d n) x).1 ≠ 0) :
    x ∈ regularSet (k+n) (modelCylinder Γ n) := by
  have hLabel : b 0 = ⟨0, chart.zero_mem⟩ := Subtype.ext h.link_zero
  have hDirection : linkDirection (0 : NormalSection Γ) = Subtype.val := by
    funext a
    simp [linkDirection, hs a]
  have hRange : range ((↑) : Γ → Vec d) = Γ := by
    ext z
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hCone : deformedCone (chart.height (b 0)).val = radialCone Γ := by
    rw [hLabel, chart.height_zero, deformedCone, hDirection, hRange]
  have hRotation : spineRotation (0 : Vec n →L[ℝ] Vec d) = id := by
    funext p
    rw [← spineRotationCLM_apply, spineRotationCLM_zero]
    rfl
  have hCylinder : cylinderAt chart Φ b 0 = modelCylinder Γ n := by
    simp only [cylinderAt, h.tilt_zero, centeredCylinder, hRotation, image_id, hCone, modelCylinder]
  let a := (splitCoords d n) x
  have ha : a.1 ∈ deformedCone (chart.height (b 0)).val := by
    rw [hCone]
    exact hx.1
  let z : deformedCone (chart.height (b 0)).val := ⟨a.1, ha⟩
  obtain ⟨B,hB⟩ := (chart.minimal (b 0)).2.2
  have hReg : is_smooth_embedded_point k z :=
    (congrArg (fun m => is_smooth_embedded_point m z) hk).mpr (hB.2.2.1 z hne)
  have hProduct := mem_regularSet_cylinderAt_of_transverse_regular (chart := chart) (Φ := Φ)
    (b := b) 0 z a.2 hReg
  rwa [hCylinder, h.tilt_zero, simonAlignedToAmbient, hRotation, id_eq,
    show (z.val,a.2) = (splitCoords d n) x by rfl, ContinuousLinearEquiv.symm_apply_apply] at hProduct

/-- Every point of the fixed comparison region has model density one. -/
theorem SimonData.hasAreaDensity_one_on_originComparisonCore
    (h : SimonData chart M Φ b σ τ C ε bounds) (hk : k = l+1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) {x : Vec (d+n)}
    (hx : x ∈ simonOriginComparisonCore Γ n) :
    HasAreaDensity (k+n) (weight (surfaceVarifold (k+n) (modelCylinder Γ n))) x 1 :=
  hasAreaDensity_one_of_mem_regularSet_modelCylinder A.compact_link hs
    (h.regularSet_modelCylinder_of_transverse_ne_zero hk hs hx.1
      (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/32).trans_le hx.2.1)))

end Schauder.Analyticity
