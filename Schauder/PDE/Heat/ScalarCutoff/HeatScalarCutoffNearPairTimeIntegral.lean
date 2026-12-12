import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffShortTimeAssembly
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffLongTimeAssembly

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- The unit square-time integral of a near-pair directional gradient difference
is bounded by the sum of the short-strip and long-strip Hölder coefficients. -/
theorem integrableOn_and_integral_norm_heatScalarCutoff_nearPair
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {F : Vec n → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ z ∂volume, ‖F z‖ ≤ (M : ℝ))
    (x y e : Vec n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hd₀ : 0 < ‖x - y‖) (hd₁ : ‖x - y‖ < 1) :
    let d := ‖x - y‖
    let G (p : Vec n) (s : ℝ) :=
      (2 * s) • (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (p - z) e • F z)
    let D (s : ℝ) := G x s - G y s
    IntegrableOn D (Ioc (0 : ℝ) 1) ∧
      (∫ s in Ioc (0 : ℝ) 1, ‖D s‖) ≤
        (2 * (2 * (M : ℝ) * ‖e‖ * (∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖)) +
          (2 * (M : ℝ) * (∫ z : Vec n,
            ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z (d⁻¹ • (x - y)) e‖)) / (1 - α)) *
          d ^ α := by
  let d := ‖x - y‖
  let K (p : Vec n) (s : ℝ) :=
    ∫ z, fderiv ℝ (heatKernel (s ^ 2)) (p - z) e • F z
  let D (s : ℝ) := (2 * s) • K x s - (2 * s) • K y s
  let J := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  let H := ∫ z : Vec n,
    ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z (d⁻¹ • (x - y)) e‖
  let A := 2 * (2 * (M : ℝ) * ‖e‖ * J)
  let B := 2 * (M : ℝ) * H
  change IntegrableOn D (Ioc (0 : ℝ) 1) ∧
    (∫ s in Ioc (0 : ℝ) 1, ‖D s‖) ≤ (A + B / (1 - α)) * d ^ α
  have hM₀ : 0 ≤ (M : ℝ) := M.property
  have hJ₀ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => norm_nonneg _
  have hA₀ : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg zero_le_two
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM₀) (norm_nonneg _)) hJ₀)
  have hB₀ : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two hM₀) hH₀
  have hshort :
      IntegrableOn D (Ioc (0 : ℝ) d) ∧
        (∫ s in Ioc (0 : ℝ) d, ‖D s‖) ≤ 2 * (d * (2 * (M : ℝ) * ‖e‖ * J)) :=
    integrableOn_and_integral_norm_heatGradient_cutoffSource_shortTime_difference
      hF hM y x e d hd₀ hd₁.le
  -- Use the unit strip only for measurability; its norm bound is not needed.
  have hunit : IntegrableOn D (Ioc (0 : ℝ) 1) :=
    (integrableOn_and_integral_norm_heatGradient_cutoffSource_shortTime_difference
      hF hM y x e 1 zero_lt_one le_rfl).1
  have hrestrict : IntegrableOn D (Ioc d 1) :=
    hunit.mono_set fun _ hs => ⟨hd₀.trans hs.1, hs.2⟩
  have hratio : ∀ s ∈ Ioc d 1, ‖D s‖ ≤ B * (d / s) := by
    intro s hs
    have hs₀ : 0 < s := hd₀.trans hs.1
    have hjac : 0 ≤ 2 * s := mul_nonneg zero_le_two hs₀.le
    have hinc : ‖K x s - K y s‖ ≤ ((M : ℝ) * d / s ^ 2) * H :=
      norm_heatGradient_cutoffSource_sub_le_normalizedHessianMoment
        hF hM hM₀ (pow_pos hs₀ 2) x y e
    calc
      ‖D s‖ = (2 * s) * ‖K x s - K y s‖ := by
        change ‖(2 * s) • K x s - (2 * s) • K y s‖ = _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hjac]
      _ ≤ (2 * s) * (((M : ℝ) * d / s ^ 2) * H) :=
        mul_le_mul_of_nonneg_left hinc hjac
      _ = B * (d / s) := by
        dsimp only [B]
        field_simp [hs₀.ne'] <;> ring
  have hlong :
      IntegrableOn D (Ioc d 1) ∧
        (∫ s in Ioc d 1, ‖D s‖) ≤ B / (1 - α) * d ^ α :=
    integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_longDifference
      hd₀ hd₁.le hα₀ hα₁ hB₀ hrestrict.aestronglyMeasurable hratio
  have hdα : d ≤ d ^ α := by
    calc
      d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁.le hα₁.le
  have hshort_bound : (∫ s in Ioc (0 : ℝ) d, ‖D s‖) ≤ A * d ^ α := by
    calc
      _ ≤ 2 * (d * (2 * (M : ℝ) * ‖e‖ * J)) := hshort.2
      _ = A * d := by
        dsimp only [A]
        ring
      _ ≤ A * d ^ α := mul_le_mul_of_nonneg_left hdα hA₀
  have hunion : Ioc (0 : ℝ) d ∪ Ioc d 1 = Ioc (0 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc hd₀.le hd₁.le
  have hdisj : Disjoint (Ioc (0 : ℝ) d) (Ioc d 1) :=
    Set.disjoint_left.2 fun _ hs ht => (not_lt_of_ge hs.2) ht.1
  constructor
  · rw [← hunion]
    exact hshort.1.union hlong.1
  · calc
      (∫ s in Ioc (0 : ℝ) 1, ‖D s‖) =
          (∫ s in Ioc (0 : ℝ) d, ‖D s‖) + (∫ s in Ioc d 1, ‖D s‖) := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hshort.1.norm hlong.1.norm]
      _ ≤ A * d ^ α + B / (1 - α) * d ^ α := add_le_add hshort_bound hlong.2
      _ = (A + B / (1 - α)) * d ^ α := (add_mul _ _ _).symm

end Schauder
