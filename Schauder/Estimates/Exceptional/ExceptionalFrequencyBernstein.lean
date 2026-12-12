module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein

/-! The tangential Laplacian is bounded on the fixed-frequency subspace of `L∞`. -/

public section

namespace Schauder

open MeasureTheory Metric
open scoped ENNReal FourierTransform Laplacian LineDeriv SchwartzMap

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The band-limited Laplacian has an `L∞` representative with the scale-two
Bernstein bound, including for data that belong only to `L∞`. -/
theorem exists_exceptionalFrequency_laplacian_Linfty :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R →
      ∀ f : Lp ℂ ∞ (volume : Measure V),
        Distribution.IsVanishingOn (𝓕 (f : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) (closedBall 0 R)ᶜ →
        ∃ g : Lp ℂ ∞ (volume : Measure V),
          Δ (f : 𝓢'(V, ℂ)) = g ∧ ‖g‖ ≤ C * R ^ 2 * ‖f‖ := by
  classical
  let n := Module.finrank ℝ V
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨B, hB, hBernstein⟩ :=
    TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier
      (E := V) (F := ℂ) (p := ∞) (q := ∞) le_rfl
  refine ⟨(n : ℝ) * B ^ 3, by positivity, fun {R} hR f hf ↦ ?_⟩
  have hterm (i : Fin n) : ∃ g : Lp ℂ ∞ (volume : Measure V),
      ∂_{e i} (∂_{e i} (f : 𝓢'(V, ℂ))) = g ∧ ‖g‖ ≤ B ^ 3 * R ^ 2 * ‖f‖ := by
    obtain ⟨g, hg, hgn⟩ :=
      hBernstein 2 (fun _ ↦ e i) hR f hf
    refine ⟨g, ?_, ?_⟩
    · rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_one] at hg
      simpa only [Fin.tail] using hg
    · simpa [e.orthonormal.norm_eq_one i, Real.rpow_natCast] using hgn
  choose g hg hgn using hterm
  refine ⟨∑ i, g i, ?_, ?_⟩
  · rw [TemperedDistribution.laplacian_eq_sum e]
    change _ = Lp.toTemperedDistributionCLM ℂ volume ∞ (∑ i, g i)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ hg i)
  · calc
      _ ≤ ∑ i, ‖g i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, B ^ 3 * R ^ 2 * ‖f‖ := Finset.sum_le_sum fun i _ ↦ hgn i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Schauder
