import Schauder.Estimates.Superlinear.Spectral.RealAngularPad
import Schauder.Estimates.Superlinear.Spectral.RealAngularRestrict

namespace Schauder

/-- Transport a diagonal relation to natural-number coordinates by zero padding,
preserving the lower bound for the diagonal and recovering the original coefficients. -/
theorem exists_realAngularDiagonalTransport {ι : Type*} (e : ι ↪ ℕ)
    (eigenvalues : ι → ℝ) (gap : ℝ) (hgap : ∀ i : ι, gap ≤ eigenvalues i) :
    ∃ (Λ : ℕ → ℝ)
      (E : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] RealAngularModes)
      (R : RealAngularModes →L[ℝ] lp (fun _ : ι => ℝ) 2),
      (∀ n : ℕ, gap ≤ Λ n) ∧
      (∀ i : ι, Λ (e i) = eigenvalues i) ∧
      (∀ n : ℕ, n ∉ Set.range e → Λ n = gap) ∧
      (∀ (z : lp (fun _ : ι => ℝ) 2) (i : ι), E z (e i) = z i) ∧
      (∀ (z : lp (fun _ : ι => ℝ) 2) (n : ℕ), n ∉ Set.range e → E z n = 0) ∧
      ‖R‖ ≤ 1 ∧
      (∀ z : lp (fun _ : ι => ℝ) 2, R (E z) = z) ∧
      (∀ (u v : lp (fun _ : ι => ℝ) 2), (∀ i : ι, v i = eigenvalues i * u i) →
        ∀ n : ℕ, E v n = Λ n * E u n) := by
  obtain ⟨E, hEon, hEoff⟩ := exists_realAngularPad e
  obtain ⟨R, hRcoord, hRnorm⟩ := exists_realAngularRestrict e
  let Λ : ℕ → ℝ := Function.extend (e : ι → ℕ) eigenvalues (fun _ => gap)
  have hΛon (i : ι) : Λ (e i) = eigenvalues i := by
    exact Function.Injective.extend_apply e.injective eigenvalues (fun _ => gap) i
  have hΛoff (n : ℕ) (hn : n ∉ Set.range e) : Λ n = gap := by
    have hpreimage : ¬ ∃ i : ι, e i = n := hn
    exact Function.extend_apply' (f := (e : ι → ℕ)) eigenvalues (fun _ => gap) n hpreimage
  refine ⟨Λ, E, R, ?_, hΛon, hΛoff, hEon, hEoff, hRnorm, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [hΛon i]
      exact hgap i
    · exact le_of_eq (hΛoff n hn).symm
  · intro z
    apply lp.ext
    funext i
    change R (E z) i = z i
    rw [hRcoord (E z) i, hEon z i]
  · intro u v huv n
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [hEon v i, hΛon i, hEon u i]
      exact huv i
    · simp only [hEoff v n hn, hEoff u n hn, mul_zero]

end Schauder
