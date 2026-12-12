import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-!
# Norms on translated and dilated cylinders
-/

namespace Schauder.Analyticity

open scoped ENNReal NNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Supremum norm on a physical cylinder domain. -/
def cylSupOn (D : Set (Point n)) (u : Point n → E) : ℝ≥0∞ :=
  ⨆ p : D, ENNReal.ofReal ‖u p‖

/-- Supremum norm plus the joint Hölder seminorm weighted by the dilation scale. -/
def cylScaledHolderOn (α : ℝ≥0) (ρ : ℝ) (D : Set (Point n)) (u : Point n → E) : ℝ≥0∞ :=
  cylSupOn D u +
    ⨆ p : D, ⨆ q : D, ⨆ (_ : p ≠ q),
      ENNReal.ofReal (ρ ^ (α : ℝ) * (‖u p - u q‖ / jointDist p.val q.val ^ (α : ℝ)))

/-- A positive spinal rescaling is injective on the ambient coordinates. -/
theorem spineRescale_injective (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (spineRescale y₀ ρ) := by
  intro p q hpq
  apply Prod.ext
  · have h : ρ * p.1 = ρ * q.1 := congrArg Prod.fst hpq
    exact mul_left_cancel₀ hρ.ne' h
  · have h : y₀ + ρ • p.2 = y₀ + ρ • q.2 := congrArg Prod.snd hpq
    exact (smul_right_injective (Vec n) hρ.ne') (add_left_cancel h)

/-- The cylinder Hölder norm depends only on the restriction to the cylinder. -/
theorem cylHolder_congr (α : ℝ≥0) (R : ℝ) {u v : Point n → E}
    (h : Set.EqOn u v (cylinder n R)) : cylHolder α R u = cylHolder α R v := by
  have he (p : cylinder n R) : u p.val = v p.val := h p.property
  simp only [cylHolder, cylSup, he]

/-- The supremum norm of the pullback equals the supremum norm on the image cylinder. -/
theorem cylSup_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ)
    (u : Point n → E) :
    cylSup R (u ∘ spineRescale y₀ ρ) = cylSupOn (spineRescale y₀ ρ '' cylinder n R) u := by
  unfold cylSup cylSupOn
  exact (Equiv.Set.image _ _ (spineRescale_injective y₀ hρ)).iSup_congr fun _ => rfl

/-- The pullback Hölder norm equals the physically scaled norm on the image cylinder. -/
theorem cylHolder_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ≥0)
    (R : ℝ) (u : Point n → E) :
    cylHolder α R (u ∘ spineRescale y₀ ρ) =
      cylScaledHolderOn α ρ (spineRescale y₀ ρ '' cylinder n R) u := by
  let e := Equiv.Set.image _ (cylinder n R) (spineRescale_injective y₀ hρ)
  unfold cylHolder cylScaledHolderOn
  rw [cylSup_spineRescale y₀ hρ]
  apply congrArg (fun c : ℝ≥0∞ => cylSupOn (spineRescale y₀ ρ '' cylinder n R) u + c)
  apply e.iSup_congr
  intro p
  symm
  apply e.iSup_congr
  intro q
  refine iSup_congr_Prop (show e p ≠ e q ↔ p ≠ q from not_congr e.injective.eq_iff) ?_
  intro _
  change ENNReal.ofReal (ρ ^ (α : ℝ) *
      (‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ /
        jointDist (spineRescale y₀ ρ p) (spineRescale y₀ ρ q) ^ (α : ℝ))) =
    ENNReal.ofReal (‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ /
      jointDist p.val q.val ^ (α : ℝ))
  have hD : 0 ≤ jointDist p.val q.val := add_nonneg (abs_nonneg _) (norm_nonneg _)
  rw [jointDist_spineRescale y₀ hρ.le, Real.mul_rpow hρ.le hD, ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hρ _).ne']

/-- Scalar multiplication scales the supremum norm by the norm of the scalar. -/
theorem cylSup_smul [NormedSpace ℝ E] (R : ℝ) (a : ℝ) (u : Point n → E) :
    cylSup R (fun p => a • u p) = ENNReal.ofReal ‖a‖ * cylSup R u := by
  simp only [cylSup, norm_smul, ENNReal.ofReal_mul (norm_nonneg a), ENNReal.mul_iSup]

end

end Schauder.Analyticity
