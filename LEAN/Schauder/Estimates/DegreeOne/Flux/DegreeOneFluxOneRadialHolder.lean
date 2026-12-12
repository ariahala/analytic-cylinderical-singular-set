import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialAxialIncrement
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialWeak

namespace Schauder

open MeasureTheory Set
open scoped ENNReal Interval NNReal

theorem one_radial_primitive_bounds {n d : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) {K : ℝ≥0}
    (hC : (3 * A / (α : ℝ)) + L / (1 - (α : ℝ)) ≤ (K : ℝ))
    {G : ℝ → Vec n → Vec d}
    (hG : ∀ y, IntervalIntegrable (fun t => G t y) volume 0 1)
    (hsize : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y, ‖G t y‖ ≤ A * t ^ ((α : ℝ) - 1))
    (hinc : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Metric.ball (0 : Vec n) 1,
      ∀ w ∈ Metric.ball (0 : Vec n) 1,
        ‖G t y - G t w‖ ≤ (L * ‖y - w‖) * t ^ ((α : ℝ) - 2)) :
    HolderOnWith K α (degreeOneRadialPrimitive G) (doubledUnit n : Set (Point n)) ∧
      ∀ p ∈ (doubledUnit n : Set (Point n)), ‖degreeOneRadialPrimitive G p‖ ≤ (K : ℝ) := by
  have ha : 0 < (α : ℝ) := hα
  have ha₁ : (α : ℝ) < 1 := hα₁
  have hAα : 0 ≤ A / (α : ℝ) := div_nonneg hA ha.le
  have hLα : 0 ≤ L / (1 - (α : ℝ)) := div_nonneg hL (sub_nonneg.mpr ha₁.le)
  have hrad (p : Point n) (hp : p ∈ (doubledUnit n : Set (Point n))) :
      |p.1| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, (abs_lt.mpr hp.1).le⟩
  have hsizeB (p : Point n) (hp : p ∈ (doubledUnit n : Set (Point n))) :
      ‖degreeOneRadialPrimitive G p‖ ≤ (K : ℝ) := by
    refine (one_radial_primitive_size ha (hrad p hp) (G := fun t => G t p.2)
      (fun t ht => hsize t ht p.2)).trans ?_
    refine (mul_le_of_le_one_right hAα ?_).trans ?_
    · simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _)
        (hrad p hp).2 ha.le
    · have hs : A / (α : ℝ) ≤ 3 * A / (α : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      linarith
  refine ⟨?_, hsizeB⟩
  intro p hp q hq
  simp only [edist_nndist]
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist]
  let P (r : ℝ) (y : Vec n) := ∫ t in (0 : ℝ)..r, G t y
  change dist (P |p.1| p.2) (P |q.1| q.2) ≤ (K : ℝ) * dist p q ^ (α : ℝ)
  have hf : |(|p.1| - |q.1|)| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (le_max_left _ _)
  have hs : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  rw [dist_eq_norm]
  calc
    _ ≤ ‖P |p.1| p.2 - P |q.1| p.2‖ + ‖P |q.1| p.2 - P |q.1| q.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A / (α : ℝ) * |(|p.1| - |q.1|)| ^ (α : ℝ) +
        (2 * A / (α : ℝ) + L / (1 - (α : ℝ))) * ‖p.2 - q.2‖ ^ (α : ℝ) :=
      add_le_add
        (one_radial_primitive_radial_increment ha ha₁.le hA (hrad p hp) (hrad q hq) (hG p.2)
          (fun t ht => hsize t ht p.2))
        (one_radial_primitive_axial_increment ha ha₁ hA hL (norm_nonneg _) (hrad q hq)
          (hG p.2) (hG q.2) (fun t ht => hsize t ht p.2) (fun t ht => hsize t ht q.2)
          (fun t ht => hinc t ht p.2 hp.2 q.2 hq.2))
    _ ≤ (3 * A / (α : ℝ) + L / (1 - (α : ℝ))) * dist p q ^ (α : ℝ) := by
      calc
        _ ≤ A / (α : ℝ) * dist p q ^ (α : ℝ) +
            (2 * A / (α : ℝ) + L / (1 - (α : ℝ))) * dist p q ^ (α : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hf ha.le) hAα)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hs ha.le)
              (add_nonneg (div_nonneg (by positivity) ha.le) hLα))
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _)

end Schauder
