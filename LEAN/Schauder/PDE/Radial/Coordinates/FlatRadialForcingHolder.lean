import Schauder.PDE.Radial.Coordinates.FlatCartesianMetric
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

namespace Schauder

open Set
open scoped NNReal ENNReal

/-- A Hölder forcing with radial decay extends by zero across the flat spine
with uniform Hölder bounds. -/
theorem holderOnWith_flatRadialForcing {k n d : ℕ} {α K : ℝ≥0}
    (hα : 0 < α) (hα₁ : α < 1) (g : Point n → Vec d)
    (hg : cylHolder α 1 g ≤ (K : ℝ≥0∞))
    (hdecay : ∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let G (x : Vec (k + n)) : Vec d := if (L x).1 = 0 then 0 else g (‖(L x).1‖, (L x).2)
    HolderOnWith (2 * K) α G (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball 0 1, ‖G x‖ ≤ (K : ℝ) * ‖(L x).1‖ ^ (α : ℝ)) := by
  intro L G
  let B : Set (Vec (k + n)) := Metric.ball 0 1
  let T (x : Vec (k + n)) : Point n := (‖(L x).1‖, (L x).2)
  have hfin := hg.trans_lt (show (K : ℝ≥0∞) < ⊤ by simp)
  have hK : (cylHolder α 1 g).toReal ≤ (K : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (by simp) hg
  have hT (x : Vec (k + n)) (hx : x ∈ B) (hx₀ : (L x).1 ≠ 0) :
      T x ∈ cylinder n 1 := by
    have hp := mapsTo_finAddEquivProd_ball k n 1 hx
    exact ⟨⟨norm_pos_iff.mpr hx₀,
      by simpa only [Metric.mem_ball, dist_zero_right] using hp.1⟩, hp.2⟩
  have hsize (x : Vec (k + n)) (hx : x ∈ B) :
      ‖G x‖ ≤ (K : ℝ) * ‖(L x).1‖ ^ (α : ℝ) := by
    by_cases hx₀ : (L x).1 = 0
    · simp only [G, hx₀, ite_true, norm_zero]
      positivity
    · simpa only [G, ite_eq_right hx₀] using hdecay (T x) (hT x hx hx₀)
  have hrad (x y : Vec (k + n)) :
      ‖(L x).1 - (L y).1‖ ≤ dist x y := by
    rw [dist_eq_norm, ← Prod.fst_sub, ← map_sub]
    exact (finAddEquivProd_norm_le k n (x - y)).1
  have htan (x y : Vec (k + n)) :
      ‖(L x).2 - (L y).2‖ ≤ dist x y := by
    rw [dist_eq_norm, ← Prod.snd_sub, ← map_sub]
    exact (finAddEquivProd_norm_le k n (x - y)).2
  have hpow : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (α : ℝ) ≤ 1 by exact_mod_cast hα₁.le)
  have hcross (x y : Vec (k + n)) (hx : x ∈ B) (hy : (L y).1 = 0) :
      ‖G x - G y‖ ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    have hyG : G y = 0 := by simp only [G, hy, ite_true]
    have hr : ‖(L x).1‖ ≤ dist x y := by simpa only [hy, sub_zero] using hrad x y
    rw [hyG, sub_zero]
    apply (hsize x hx).trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hr α.coe_nonneg) K.coe_nonneg).trans
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [K.coe_nonneg])
      (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, hsize⟩
  intro x hx y hy
  have hdist : dist (G x) (G y) ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm]
    by_cases hy₀ : (L y).1 = 0
    · exact hcross x y hx hy₀
    by_cases hx₀ : (L x).1 = 0
    · rw [norm_sub_rev (G x) (G y), dist_comm x y]
      exact hcross y x hy hx₀
    have hj : jointDist (T x) (T y) ≤ 2 * dist x y := by
      unfold jointDist
      change |‖(L x).1‖ - ‖(L y).1‖| + ‖(L x).2 - (L y).2‖ ≤ _
      rw [two_mul]
      exact add_le_add ((abs_norm_sub_norm_le _ _).trans (hrad x y)) (htan x y)
    have hnorm : ‖G x - G y‖ ≤ (cylHolder α 1 g).toReal *
        jointDist (T x) (T y) ^ (α : ℝ) := by
      simpa only [G, T, ite_eq_right hx₀, ite_eq_right hy₀] using
        norm_sub_le_cylHolder_mul_on hfin (hT x hx hx₀) (hT y hy hy₀)
    have hJ : 0 ≤ jointDist (T x) (T y) := add_nonneg (abs_nonneg _) (norm_nonneg _)
    calc
      _ ≤ (K : ℝ) * jointDist (T x) (T y) ^ (α : ℝ) :=
        hnorm.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hJ _))
      _ ≤ (K : ℝ) * (2 * dist x y) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hJ hj α.coe_nonneg) K.coe_nonneg
      _ ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (K : ℝ) 2] using
          mul_le_mul_of_nonneg_left hpow K.coe_nonneg
  have hh := ENNReal.ofReal_le_ofReal hdist
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at hh
  simpa only [edist_dist] using hh

end Schauder
