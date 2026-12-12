import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedArguments
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedRange

/-! # The manuscript mixed norms and the Hölder fields of arguments and sources -/

namespace Schauder.Analyticity

open TauCeti
open scoped ENNReal NNReal

noncomputable section

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1800

variable {n l d k s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0} {R : ℝ}

private theorem joint_pair_components {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Point n → E × F} {B : ℝ≥0∞}
    (hu : cylHolder α R u ≤ B) :
    cylHolder α R (fun p => (u p).1) ≤ B ∧ cylHolder α R (fun p => (u p).2) ≤ B :=
  ⟨(cylHolder_comp_contraction_le (ContinuousLinearMap.fst ℝ E F)
    (ContinuousLinearMap.norm_fst_le ..) α R u).trans hu,
    (cylHolder_comp_contraction_le (ContinuousLinearMap.snd ℝ E F)
    (ContinuousLinearMap.norm_snd_le ..) α R u).trans hu⟩

private theorem sum_coordinate_bounds (x : ℝ) (hx : 0 ≤ x) :
    let B := ENNReal.ofReal (2*x)
    B+B+B+B+B+B+B+B = ENNReal.ofReal (16*x) ∧ B+B+B = ENNReal.ofReal (6*x) := by
  intro B
  let y : ℝ≥0 := ⟨2*x, mul_nonneg (by norm_num) hx⟩
  have hb : B = (y : ℝ≥0∞) := by
    change ENNReal.ofReal (y:ℝ) = (y:ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  rw [hb]
  simp only [← ENNReal.coe_add]
  constructor
  · rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    change 2*x+2*x+2*x+2*x+2*x+2*x+2*x+2*x = 16*x
    ring
  · rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    change 2*x+2*x+2*x = 6*x
    ring

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1600000 in
/-- The sum of the eight mixed seminorms is controlled by the norm of any
Hölder field representing the eight weighted arguments on the cylinder. -/
theorem SimonWeakTranslationTrial.mixedSeminorm_le_of_jointCylinderArguments
    (T : SimonWeakTranslationTrial A k n s R)
    (w : HolderSpace α (JointCylinder n R) (SimonMixedArguments A k n s))
    (h : ∀ p : JointCylinder n R, T.mixedArguments p.point = w p) :
    T.mixedSeminorm α ≤ ENNReal.ofReal (16 * ‖w‖) := by
  let B := ENNReal.ofReal (2*‖w‖)
  have hX : cylHolder α R T.mixedArguments ≤ B := cylHolder_le_of_jointCylinderHolder w _ h
  obtain ⟨a,b⟩ := joint_pair_components hX
  obtain ⟨a₁,a₂⟩ := joint_pair_components a
  obtain ⟨b₁,b₂⟩ := joint_pair_components b
  obtain ⟨h₁,h₂⟩ := joint_pair_components a₁
  obtain ⟨h₃,h₄⟩ := joint_pair_components a₂
  obtain ⟨h₅,h₆⟩ := joint_pair_components b₁
  obtain ⟨h₇,h₈⟩ := joint_pair_components b₂
  unfold mixedSeminorm cylMinimalXOn
  simp only [cylScaledHolderOn_one_cylinder]
  calc
    _ ≤ B+B+B+B+B+B+B+B :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
    _ = _ := (sum_coordinate_bounds ‖w‖ (norm_nonneg w)).1

/-- Bound the three original source seminorms from a Hölder field in the
physical high, translation and degree-one target. Only the values of the
representatives on the positive cylinder enter the estimate. -/
theorem cylMinimalYOn_le_of_jointCylinderSource
    (w : HolderSpace α (JointCylinder n R) (SimonMixedSourceRange A k s))
    (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d)
    (f₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (h : ∀ p : JointCylinder n R, (fH p.point,f₀ p.point,f₁ p.point) =
      ((w p).1.val,(w p).2.1,(w p).2.2)) :
    cylMinimalYOn A k α 1 (cylinder n R) fH f₀ f₁ ≤ ENNReal.ofReal (6*‖w‖) := by
  classical
  let u (p : Point n) := if hp : p ∈ cylinder n R then w (JointCylinder.ofMem p hp) else 0
  have he (p : JointCylinder n R) : u p.point = w p := by
    simpa only [u, dite_eq_left p.property] using
      (show w (JointCylinder.ofMem p.point p.property) = w p from rfl)
  let B := ENNReal.ofReal (2*‖w‖)
  have hw : cylHolder α R u ≤ B := cylHolder_le_of_jointCylinderHolder w u he
  obtain ⟨hH,hl⟩ := joint_pair_components hw
  obtain ⟨h₀,h₁⟩ := joint_pair_components hl
  have hH' : cylHolder α R (fun p => (u p).1.val) ≤ B := hH
  have hEq (p : Point n) (hp : p ∈ cylinder n R) :
      (fH p,f₀ p,f₁ p) = ((u p).1.val,(u p).2.1,(u p).2.2) := by
    simp only [u, dite_eq_left hp]
    exact h (JointCylinder.ofMem p hp)
  have bh : cylHolder α R fH ≤ B := (cylHolder_congr α R (u := fH)
    (v := fun p => (u p).1.val)
    (fun p hp => congrArg Prod.fst (hEq p hp))).trans_le hH'
  have b₀ : cylHolder α R f₀ ≤ B := (cylHolder_congr α R (u := f₀)
    (v := fun p => (u p).2.1) (fun p hp => congrArg (fun x => x.2.1) (hEq p hp))).trans_le h₀
  have b₁ : cylHolder α R f₁ ≤ B := (cylHolder_congr α R (u := f₁)
    (v := fun p => (u p).2.2) (fun p hp => congrArg (fun x => x.2.2) (hEq p hp))).trans_le h₁
  unfold cylMinimalYOn
  simp only [cylScaledHolderOn_one_cylinder]
  calc
    _ ≤ B+B+B := add_le_add (add_le_add bh b₀) b₁
    _ = _ := (sum_coordinate_bounds ‖w‖ (norm_nonneg w)).2

end
end Schauder.Analyticity
