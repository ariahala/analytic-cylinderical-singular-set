import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxRemainder

/-! # Quadratic estimates for weighted divergences of Sobolev-valued currents -/

namespace Schauder.Analyticity

open scoped ContDiff ENNReal NNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The weighted divergence of currents with vanishing first jets has quadratic
size and a two-input difference bound in the joint norm of the current input
and its weighted derivatives. -/
theorem exists_simonScaledEulerFlux_flat_cylHolder_le (m : ℕ) (M : Fin (n+1) → E → F)
    (hM : ∀ j, ContDiffAt ℝ 3 (M j) 0) (h₀ : ∀ j, M j 0 = 0)
    (h₁ : ∀ j, fderiv ℝ (M j) 0 = 0) :
    let Q := simonScaledEulerFlux m M (fun _ => 0)
    ∃ K ≥ 0, ∃ δ > 0, ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ)
      (u z : Point N → E × (Fin (n+1) → E)),
      0 ≤ B → B < δ → 0 ≤ Δ →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
      cylHolder α R (fun p => Q (u p)) ≤ ENNReal.ofReal (K * B^2) ∧
      cylHolder α R (fun p => Q (u p) - Q (z p)) ≤ ENNReal.ofReal (K * B * Δ) := by
  intro Q
  have hQ := contDiffAt_simonScaledEulerFlux m M (fun _ => 0) hM contDiffAt_const
  have hQ₀ : Q 0 = 0 := by simp [Q, simonScaledEulerFlux, h₀]
  have hQ₁ : fderiv ℝ Q 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [fderiv_simonScaledEulerFlux_zero m M (fun _ => 0)
      (fun j => (hM j).of_le (by norm_num)) (differentiableAt_const 0)]
    simp [h₁]
  obtain ⟨C,hC,δ,hδ,h⟩ := exists_taylorRemainder_cylHolder_le_of_contDiffAt hQ
  refine ⟨3*C,by positivity,δ,hδ,?_⟩
  intro N α R B Δ u z hB hSmall hΔ hu hz huz
  have hzero : cylHolder α R (fun _ : Point N => (0 : E × (Fin (n+1) → E))) ≤
      ENNReal.ofReal B := by simp [cylHolder,cylSup]
  have hsize := h α R B B u (fun _ => 0) hB hSmall hB hu hzero (by simpa only [sub_zero] using hu)
  have hdiff := h α R B Δ u z hB hSmall hΔ hu hz huz
  constructor
  · simpa only [show simonScaledEulerFlux m M (fun _ => 0) = Q from rfl, hQ₀,hQ₁,
      sub_zero,zero_apply,pow_two,mul_assoc] using hsize
  · simpa only [show simonScaledEulerFlux m M (fun _ => 0) = Q from rfl, hQ₀,hQ₁,
      sub_zero,zero_apply] using hdiff

end
end Schauder.Analyticity
