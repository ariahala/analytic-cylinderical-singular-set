import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorTaylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The six independent directions of the Simon area covector -/

namespace Schauder.Analyticity

open ContinuousLinearMap Set
open scoped ContDiff

noncomputable section

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n d l : ℕ}

local notation "𝒥" => SimonAreaFirstJet E n d l

/-- Vary the link label alone. -/
def simonAreaLabelSlot : E →ₗᵢ[ℝ] 𝒥 :=
  LinearIsometry.inl ℝ E _

/-- Vary the center gradient alone. -/
def simonAreaCenterGradientSlot : (Point n →L[ℝ] Vec d) →ₗᵢ[ℝ] 𝒥 :=
  (LinearIsometry.inr ℝ E _).comp (LinearIsometry.inl ℝ _ _)

/-- Vary the scaled label gradient alone. -/
def simonAreaScaledLabelGradientSlot : (Point n →L[ℝ] E) →ₗᵢ[ℝ] 𝒥 :=
  (LinearIsometry.inr ℝ E _).comp
    ((LinearIsometry.inr ℝ _ _).comp (LinearIsometry.inl ℝ _ _))

/-- Vary the divided height alone. -/
def simonAreaDividedHeightSlot : Vec d →ₗᵢ[ℝ] 𝒥 :=
  (LinearIsometry.inr ℝ E _).comp
    ((LinearIsometry.inr ℝ _ _).comp
      ((LinearIsometry.inr ℝ _ _).comp (LinearIsometry.inl ℝ _ _)))

/-- Vary the base gradient of the undivided height alone. -/
def simonAreaBaseHeightGradientSlot : (Point n →L[ℝ] Vec d) →ₗᵢ[ℝ] 𝒥 :=
  (LinearIsometry.inr ℝ E _).comp
    ((LinearIsometry.inr ℝ _ _).comp
      ((LinearIsometry.inr ℝ _ _).comp
        ((LinearIsometry.inr ℝ _ _).comp (LinearIsometry.inl ℝ _ _))))

/-- Vary the covariant angular derivative of the divided height alone. -/
def simonAreaAngularGradientSlot : (Vec l →L[ℝ] Vec d) →ₗᵢ[ℝ] 𝒥 :=
  (LinearIsometry.inr ℝ E _).comp
    ((LinearIsometry.inr ℝ _ _).comp
      ((LinearIsometry.inr ℝ _ _).comp
        ((LinearIsometry.inr ℝ _ _).comp (LinearIsometry.inr ℝ _ _))))

/-- An independent first jet is the sum of its six single-slot injections. -/
theorem sum_simonAreaFirstJet_slots (z : 𝒥) :
    simonAreaLabelSlot z.1 + simonAreaCenterGradientSlot z.2.1 +
      simonAreaScaledLabelGradientSlot z.2.2.1 + simonAreaDividedHeightSlot z.2.2.2.1 +
      simonAreaBaseHeightGradientSlot z.2.2.2.2.1 + simonAreaAngularGradientSlot z.2.2.2.2.2 = z := by
  change ((z.1,0,0,0,0,0) : 𝒥) + (0,z.2.1,0,0,0,0) + (0,0,z.2.2.1,0,0,0) +
    (0,0,0,z.2.2.2.1,0,0) + (0,0,0,0,z.2.2.2.2.1,0) + (0,0,0,0,0,z.2.2.2.2.2) = z
  rcases z with ⟨a,b,c,d,e,f⟩
  simp only [Prod.mk_add_mk, zero_add, add_zero]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restrict a full area covector to one fixed jet slot. -/
noncomputable def simonAreaCovectorSlotL (I : Z →ₗᵢ[ℝ] X) :
    (X →L[ℝ] Y) →L[ℝ] (Z →L[ℝ] Y) :=
  (compL ℝ Z X Y).flip I.toContinuousLinearMap

@[simp] theorem simonAreaCovectorSlotL_apply (I : Z →ₗᵢ[ℝ] X) (Q : X →L[ℝ] Y) (u : Z) :
    simonAreaCovectorSlotL I Q u = Q (I u) := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The full covector is exactly the sum of its six partial covectors. -/
theorem simonAreaCovector_apply_eq_sum_slots (Q : 𝒥 →L[ℝ] Y) (z : 𝒥) :
    Q z = simonAreaCovectorSlotL simonAreaLabelSlot Q z.1 +
      simonAreaCovectorSlotL simonAreaCenterGradientSlot Q z.2.1 +
      simonAreaCovectorSlotL simonAreaScaledLabelGradientSlot Q z.2.2.1 +
      simonAreaCovectorSlotL simonAreaDividedHeightSlot Q z.2.2.2.1 +
      simonAreaCovectorSlotL simonAreaBaseHeightGradientSlot Q z.2.2.2.2.1 +
      simonAreaCovectorSlotL simonAreaAngularGradientSlot Q z.2.2.2.2.2 := by
  conv_lhs => rw [← sum_simonAreaFirstJet_slots z]
  simp only [map_add, simonAreaCovectorSlotL_apply]

/-- Restricting the derivative to a slot is differentiating the affine
variation in that slot and holding the other five fixed. -/
theorem fderiv_simonAreaCovectorSlot (I : Z →ₗᵢ[ℝ] X) {F : X → Y} {z : X}
    (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ (fun u : Z => F (z + I u)) 0 = simonAreaCovectorSlotL I (fderiv ℝ F z) := by
  have hd : HasFDerivAt F (fderiv ℝ F z) (z + I 0) := by
    simpa only [map_zero, add_zero] using hF.hasFDerivAt
  exact (hd.comp 0 (I.toContinuousLinearMap.hasFDerivAt.const_add z)).fderiv

/-- Restriction to one slot has operator norm at most one. -/
theorem norm_simonAreaCovectorSlotL_le (I : Z →ₗᵢ[ℝ] X) :
    ‖(simonAreaCovectorSlotL I : (X →L[ℝ] Y) →L[ℝ] (Z →L[ℝ] Y))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (Q : X →L[ℝ] Y) => ?_
  change ‖Q.comp I.toContinuousLinearMap‖ ≤ 1 * ‖Q‖
  calc
    _ ≤ ‖Q‖ * ‖I.toContinuousLinearMap‖ := Q.opNorm_comp_le _
    _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left I.norm_toContinuousLinearMap_le Q.opNorm_nonneg
    _ = _ := by rw [mul_one,one_mul]

/-- Each slot restriction of an analytic Sobolev covector is analytic and
keeps the original constants in its factorial bound. -/
theorem analyticOnNhd_simonAreaCovectorSlot_of_factorial_bound [CompleteSpace Y] (I : Z →ₗᵢ[ℝ] X)
    {F : X → Y} {U : Set X} {C L : ℝ} (hF : AnalyticOnNhd ℝ (fderiv ℝ F) U)
    (hbound : ∀ b ∈ U, ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fderiv ℝ F) b‖ ≤
      (m.factorial : ℝ) * (C * L ^ m)) :
    let Q := fun b => simonAreaCovectorSlotL I (fderiv ℝ F b)
    AnalyticOnNhd ℝ Q U ∧ ∀ b ∈ U, ∀ m : ℕ,
      ‖iteratedFDeriv ℝ m Q b‖ ≤ (m.factorial : ℝ) * (C * L ^ m) := by
  intro Q
  let R : (X →L[ℝ] Y) →L[ℝ] (Z →L[ℝ] Y) := simonAreaCovectorSlotL I
  refine ⟨fun b hb => (R.analyticAt _).comp (hF b hb), ?_⟩
  intro b hb m
  have hSmooth : ContDiffAt ℝ ∞ (fderiv ℝ F) b := (hF b hb).contDiffAt
  change ‖iteratedFDeriv ℝ m (R ∘ fderiv ℝ F) b‖ ≤ _
  calc
    _ ≤ ‖R‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ F) b‖ :=
      R.norm_iteratedFDeriv_comp_left hSmooth (by simp)
    _ ≤ ‖iteratedFDeriv ℝ m (fderiv ℝ F) b‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (norm_simonAreaCovectorSlotL_le I)
    _ ≤ _ := hbound b hb m

end

end Schauder.Analyticity
