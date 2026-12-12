import Schauder.Estimates.DegreeOne.Reduction.DegreeOneRadialPrimitiveHolder
import Schauder.PDE.Radial.Coordinates.RadialCoordinatePoissonSourceBounds
import Schauder.Estimates.Translation.TranslationRemainderFluxBounds

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_tensor_flux_holder :
∀ {k n d : ℕ} (hk : 2 ≤ k) {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (f : Point n → Vec d), cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0) →
    ∀ (i j : Fin k),
    let E := Vec k × Vec n
    let D : Set E := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let b (p : E) : Vec d := if p.1 = 0 then 0 else
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • f (s * ‖p.1‖, p.2)
    let T (p : E) : Vec d := (p.1 j / ‖p.1‖) • ((p.1 i / ‖p.1‖) • b p)
    HolderOnWith (6 * K) α T D ∧
      ∀ p ∈ D, ‖T p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
  intro k n d hk α K hα hα₁ f hf hspine i j E D b T
  obtain ⟨hb, hbsize⟩ :=
    degree_one_radial_primitive_holder (k := k) hk hα hα₁ f hf hspine

  let P : E →L[ℝ] Vec k := ContinuousLinearMap.fst ℝ (Vec k) (Vec n)
  have hP : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one (fun p => ?_)
    change ‖p.1‖ ≤ 1 * ‖p‖
    rw [one_mul, Prod.norm_def]
    exact le_max_left _ _
  have hradius (p : E) (hp : p ∈ D) : ‖P p‖ ≤ 1 := by
    have hp₁ : p.1 ∈ Metric.ball (0 : Vec k) 1 := hp.1
    have hlt : ‖p.1‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hp₁
    exact hlt.le

  have hcoord (a : Fin k) (p : E) : |p.1 a / ‖p.1‖| ≤ 1 := by
    by_cases hr : ‖p.1‖ = 0
    · rw [hr, div_zero, abs_zero]
      exact zero_le_one
    · have hrpos : 0 < ‖p.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
      rw [abs_div, abs_of_pos hrpos]
      apply (div_le_iff₀ hrpos).2
      simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le p.1 a

  have hzero : HolderOnWith 0 α (fun _ : E => (0 : Vec d)) D := by
    intro p hp q hq
    simp
  have hzero_size : ∀ p ∈ D, ‖(0 : Vec d)‖ ≤ ((0 : ℝ≥0) : ℝ) := by
    intro p hp
    simp

  have hlift (a : Fin k) {C : ℝ≥0} {H : E → Vec d}
      (hH : HolderOnWith C α H D)
      (hHsize : ∀ p ∈ D, ‖H p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ)) :
      HolderOnWith (C + 2 * K) α
          (fun p : E => (p.1 a / ‖p.1‖) • H p) D ∧
        ∀ p ∈ D, ‖(p.1 a / ‖p.1‖) • H p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) a
    have hL : ‖L‖ ≤ 1 := by
      refine L.opNorm_le_bound zero_le_one (fun x => ?_)
      change ‖x a‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using PiLp.norm_apply_le x a
    obtain ⟨hQ, _⟩ := radialCoordinate_poissonSource_bounds P L hP hL
      (K := C) (M := K) (L := 0) (N := 0) hα hα₁ hH hzero hradius hHsize hzero_size
    change HolderOnWith (C + 2 * K + 2 * 0) α
      (fun p : E => (p.1 a / ‖p.1‖) • H p + (2 : ℝ) • (0 : Vec d)) D at hQ
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, add_zero, smul_zero] using hQ
    · intro p hp
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ 1 * ‖H p‖ := mul_le_mul_of_nonneg_right (hcoord a p) (norm_nonneg _)
        _ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
          simpa only [one_mul] using hHsize p hp

  obtain ⟨hi, hisize⟩ := hlift i hb hbsize
  rw [show (2 : ℝ≥0) * K + 2 * K = 4 * K by ring] at hi
  obtain ⟨hj, hjsize⟩ := hlift j hi hisize
  rw [show (4 : ℝ≥0) * K + 2 * K = 6 * K by ring] at hj
  exact ⟨hj, hjsize⟩

end Schauder
