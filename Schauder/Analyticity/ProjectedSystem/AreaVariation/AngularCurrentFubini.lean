import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating angular currents against base test derivatives -/

namespace Schauder.Analyticity

open MeasureTheory Set

variable {P X I J : Type*} [MeasurableSpace P] [MeasurableSpace X] [Fintype I] [Fintype J]
variable {μ : Measure P} {ν : Measure X} [SFinite μ] [SFinite ν]

/-- Integrating a separated test against finitely many angular currents gives
the integral of the test against the angularly integrated current.
It suffices for each tested component to be integrable on its product cell. -/
theorem sum_setIntegral_product_eq_setIntegral_angularCurrent
    (B : Set P) (cell : I → Set X) (a : J → P → ℝ) (G : I → J → P × X → ℝ)
    (hint : ∀ i j, IntegrableOn (fun z : P × X => a j z.1 * G i j z) (B ×ˢ cell i) (μ.prod ν)) :
    (∑ i, ∫ z in B ×ˢ cell i, ∑ j, a j z.1 * G i j z ∂μ.prod ν) =
      ∫ p in B, ∑ j, a j p * ∑ i, ∫ x in cell i, G i j (p,x) ∂ν ∂μ := by
  let g (i : I) (j : J) (p : P) := a j p * ∫ x in cell i, G i j (p,x) ∂ν
  have hbase (i : I) (j : J) : IntegrableOn (g i j) B μ := by
    have h := hint i j
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    change Integrable (g i j) (μ.restrict B)
    simpa only [g, integral_const_mul] using h.integral_prod_left
  have hsplit (i : I) (j : J) :
      (∫ z in B ×ˢ cell i, a j z.1 * G i j z ∂μ.prod ν) = ∫ p in B, g i j p ∂μ := by
    simpa only [g, integral_const_mul] using
      setIntegral_prod (fun z : P × X => a j z.1 * G i j z) (hint i j)
  calc
    _ = ∑ i, ∑ j, ∫ p in B, g i j p ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hint i j)]
      exact Finset.sum_congr rfl fun j _ => hsplit i j
    _ = ∑ j, ∑ i, ∫ p in B, g i j p ∂μ := Finset.sum_comm
    _ = ∫ p in B, ∑ j, ∑ i, g i j p ∂μ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hbase i j)]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun i _ => hbase i j).symm
    _ = _ := by simp only [g, Finset.mul_sum]

end Schauder.Analyticity
