import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralWeights

/-! Rescale real graph rows to one and two additional Sobolev orders. -/

namespace Schauder

open scoped ENNReal

private theorem exists_realAngularDiagonal {I : Type*} (w : I → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ i, |w i| ≤ K) :
    ∃ D : (lp (fun _ : I => ℝ) 2) →L[ℝ] lp (fun _ : I => ℝ) 2,
      ‖D‖ ≤ K ∧ ∀ x i, D x i = w i * x i := by
  let d : lp (fun _ : I => ℝ) ∞ := ⟨w, memℓp_infty ⟨K, by
    rintro _ ⟨i, rfl⟩
    simpa only [Real.norm_eq_abs] using hw i⟩⟩
  refine ⟨lp.diagonalCLM d, ?_, fun x i => lp.diagonalCLM_apply d x i⟩
  rw [lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le hK fun i => by
    simpa only [Real.norm_eq_abs] using hw i

/-- The real graph rows can be rescaled to the Sobolev weights by two
bounded diagonal multipliers. Their bounds only use the gap and shift. -/
theorem exists_superlinear_realGraphRescaling {I : Type*} (eigen : I → ℝ)
    {gap c : ℝ} (hgap : 0 < gap) (hc : 0 ≤ c) (heigen : ∀ i, gap ≤ eigen i) :
    ∃ D₁ D₂ : (lp (fun _ : I => ℝ) 2) →L[ℝ] lp (fun _ : I => ℝ) 2,
      ‖D₁‖ ≤ √(1 + c / gap) ∧ ‖D₂‖ ≤ 1 + c / gap ∧
      (∀ x i, D₁ x i = (√(eigen i + c) / √(eigen i)) * x i) ∧
      (∀ x i, D₂ x i = ((eigen i + c) / eigen i) * x i) := by
  have he (i : I) : 0 < eigen i := hgap.trans_le (heigen i)
  have h1 (i : I) : |√(eigen i + c) / √(eigen i)| ≤ √(1 + c / gap) := by
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      div_le_iff₀ (Real.sqrt_pos.2 (he i))]
    exact (superlinear_spectral_weight_comparison hgap hc (heigen i)).2.2.2
  have h2 (i : I) : |(eigen i + c) / eigen i| ≤ 1 + c / gap := by
    rw [abs_of_nonneg (div_nonneg (add_nonneg (he i).le hc) (he i).le), div_le_iff₀ (he i)]
    exact (superlinear_spectral_weight_comparison hgap hc (heigen i)).2.1
  obtain ⟨D₁, hn1, hD1⟩ := exists_realAngularDiagonal _ (Real.sqrt_nonneg _) h1
  obtain ⟨D₂, hn2, hD2⟩ := exists_realAngularDiagonal _
    (add_nonneg zero_le_one (div_nonneg hc hgap.le)) h2
  exact ⟨D₁, D₂, hn1, hn2, hD1, hD2⟩

end Schauder
