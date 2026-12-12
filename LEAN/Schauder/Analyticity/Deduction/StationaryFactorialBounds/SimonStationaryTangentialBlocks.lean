import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSpace
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Canonical angular representatives in the localized mixed norm -/

namespace Schauder.Analyticity
open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace
noncomputable section

variable {l d k n s b : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem exists_value_representative {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) :
    ∃ P : E →L[ℝ] E, ‖P‖ ≤ 1 ∧ (∀ x, L (P x) = L x) ∧ (∀ x y, L x = L y → P x = P y) := by
  let K := L.ker
  let : CompleteSpace K := L.isClosed_ker.completeSpace_coe
  refine ⟨Kᗮ.starProjection, Kᗮ.starProjection_norm_le, ?_, ?_⟩
  · intro x
    rw [Submodule.starProjection_orthogonal_val, map_sub]
    have hz : L (K.starProjection x) = 0 := K.starProjection_apply_mem x
    rw [hz,sub_zero]
  · intro x y he
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (show x-y ∈ K by
      change L (x-y) = 0
      rw [map_sub,he,sub_self])

/-- The order-zero components restricted to their integration cells. -/
def stationaryTensorCellValues (A : LinkAtlas l Γ) (b s : ℕ) :
    LinkTensorSobolev A b s →L[ℝ]
      ((i : Fin A.count) → (Fin b → Fin d) → Lp (Vec d) 2 (volume.restrict (A.integrationCell i))) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun a =>
    (LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 (A.integrationCell i)).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : LinkTensorJetIndex A b s =>
        Lp (Vec d) 2 (volume : Measure (Vec l))) ⟨⟨0,Nat.zero_lt_succ s⟩,i,a⟩).comp
        (linkTensorSobolevSubspace A b s).subtypeL)

theorem stationaryTensorCellValues_eq_iff (A : LinkAtlas l Γ) (x y : LinkTensorSobolev A b s) :
    stationaryTensorCellValues A b s x = stationaryTensorCellValues A b s y ↔
      ∀ i : Fin A.count, ∀ᵐ u ∂(volume : Measure (Vec l)), u ∈ A.integrationCell i →
        ∀ a : Fin b → Fin d, linkTensorValueComponent A x i a u = linkTensorValueComponent A y i a u := by
  let μ : Measure (Vec l) := volume
  have eq_iff (i : Fin A.count) (a : Fin b → Fin d) :
      stationaryTensorCellValues A b s x i a = stationaryTensorCellValues A b s y i a ↔
      ∀ᵐ u ∂(μ.restrict (A.integrationCell i)),
        linkTensorValueComponent A x i a u = linkTensorValueComponent A y i a u := by
    let S := A.integrationCell i
    let X := linkTensorValueComponent A x i a
    let Y := linkTensorValueComponent A y i a
    let L := LpToLpRestrictCLM (Vec l) (Vec d) ℝ μ 2 S
    change L X = L Y ↔ _
    have hx := LpToLpRestrictCLM_coeFn ℝ S X
    have hy := LpToLpRestrictCLM_coeFn ℝ S Y
    constructor
    · intro h
      filter_upwards [hx,hy] with u hu hv
      change X u = Y u
      exact hu.symm.trans ((congrArg (fun z : Lp (Vec d) 2 (μ.restrict S) => z u) h).trans hv)
    · intro h
      apply Lp.ext
      filter_upwards [hx,hy,h] with u hu hv huv
      exact hu.trans (huv.trans hv.symm)
  constructor
  · intro h i
    rw [← ae_restrict_iff' (A.measurableSet_integrationCell i), ae_all_iff]
    intro a
    exact (eq_iff i a).mp (congrFun (congrFun h i) a)
  · intro h
    funext i a
    apply (eq_iff i a).mpr
    exact ((ae_restrict_iff' (A.measurableSet_integrationCell i)).2 (h i)).mono fun u hu => hu a

private theorem exists_stationaryTensorRep (A : LinkAtlas l Γ) (b s : ℕ) :
    ∃ P : LinkTensorSobolev A b s →L[ℝ] LinkTensorSobolev A b s,
      ‖P‖ ≤ 1 ∧ (∀ x, stationaryTensorCellValues A b s (P x) = stationaryTensorCellValues A b s x) ∧
        ∀ x y, stationaryTensorCellValues A b s x = stationaryTensorCellValues A b s y → P x = P y := by
  let : CompleteSpace (LinkTensorSobolev A b s) := isClosed_closure.completeSpace_coe
  exact exists_value_representative (stationaryTensorCellValues A b s)

/-- The minimum-norm lift of the tensor values visible to the weak angular equations. -/
def stationaryTensorRep (A : LinkAtlas l Γ) (b s : ℕ) :
    LinkTensorSobolev A b s →L[ℝ] LinkTensorSobolev A b s :=
  (exists_stationaryTensorRep A b s).choose

theorem stationaryTensorRep_norm_le (A : LinkAtlas l Γ) (b s : ℕ) : ‖stationaryTensorRep A b s‖ ≤ 1 :=
  (exists_stationaryTensorRep A b s).choose_spec.1

theorem stationaryTensorRep_values (A : LinkAtlas l Γ) (x : LinkTensorSobolev A b s) :
    stationaryTensorCellValues A b s (stationaryTensorRep A b s x) = stationaryTensorCellValues A b s x :=
  (exists_stationaryTensorRep A b s).choose_spec.2.1 x

theorem stationaryTensorRep_eq (A : LinkAtlas l Γ) (x y : LinkTensorSobolev A b s)
    (h : stationaryTensorCellValues A b s x = stationaryTensorCellValues A b s y) :
    stationaryTensorRep A b s x = stationaryTensorRep A b s y :=
  (exists_stationaryTensorRep A b s).choose_spec.2.2 x y h

@[simp] theorem stationaryTensorRep_idem (A : LinkAtlas l Γ) (x : LinkTensorSobolev A b s) :
    stationaryTensorRep A b s (stationaryTensorRep A b s x) = stationaryTensorRep A b s x :=
  stationaryTensorRep_eq A _ _ (stationaryTensorRep_values A x)

end
end Schauder.Analyticity
