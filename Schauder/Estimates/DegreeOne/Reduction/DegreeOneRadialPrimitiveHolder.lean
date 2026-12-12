import Schauder.PDE.Radial.Flux.RadialFluxPrimitiveHolder
import Schauder.Estimates.Translation.Trace.GradientSpineTrace
import Schauder.Estimates.Translation.TranslationRemainderFluxBounds

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_radial_primitive_holder :
∀ {k n d : ℕ} (hk : 2 ≤ k) {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (f : Point n → Vec d), cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0) →
    let E := Vec k × Vec n
    let D : Set E := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let b (p : E) : Vec d := if p.1 = 0 then 0 else
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • f (s * ‖p.1‖, p.2)
    HolderOnWith (2 * K) α b D ∧
      ∀ p ∈ D, ‖b p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
  intro k n d hk α K hα hα₁ f hf hspine E D b
  have hα0 : 0 ≤ (α : ℝ) := α.coe_nonneg
  have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hfin : cylHolder α 1 f < ⊤ := hf.trans_lt (by simp)
  have hreal : (cylHolder α 1 f).toReal ≤ (K : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (by simp) hf
  have hjoint_nonneg (p q : Point n) : 0 ≤ jointDist p q := by
    unfold jointDist
    exact add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hinc (p : Point n) (hp : p ∈ cylinder n 1)
      (q : Point n) (hq : q ∈ cylinder n 1) :
      ‖f p - f q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ) :=
    (norm_sub_le_cylHolder_mul_on hfin hp hq).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (hjoint_nonneg p q) _))
  obtain ⟨hBrad, hBjoint⟩ :=
    radialFluxPrimitive_joint_bounds k n d hk α hα hα₁
      1 zero_lt_one K f hinc hspine
  have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 1 ≤ (k : ℝ) - 1 := by linarith only [hkreal]
  have hmass : (K : ℝ) / ((k : ℝ) - 1) ≤ (K : ℝ) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hden)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hK

  let P : E → Point n := fun p => (‖p.1‖, p.2)
  have hP (p : E) (hp : p ∈ D) (hz : p.1 ≠ 0) : P p ∈ cylinder n 1 := by
    have hball : p.1 ∈ Metric.ball (0 : Vec k) 1 := hp.1
    have hr : ‖p.1‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hball
    exact ⟨⟨norm_pos_iff.mpr hz, hr⟩, hp.2⟩
  have hb_zero (p : E) (hz : p.1 = 0) : b p = 0 := by
    simp only [b, if_pos hz]
  have hb_off (p : E) (hz : p.1 ≠ 0) :
      b p = ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (k - 2) • f (s * (P p).1, (P p).2) := by
    simpa only [b, if_neg hz, P] using
      (intervalIntegral.integral_of_le (f := fun s : ℝ =>
        s ^ (k - 2) • f (s * ‖p.1‖, p.2)) (zero_le_one : (0 : ℝ) ≤ 1))
  have hsize (p : E) (hp : p ∈ D) : ‖b p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
    by_cases hz : p.1 = 0
    · rw [hb_zero p hz, norm_zero]
      exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hb_off p hz]
      exact (hBrad (P p) (hP p hp hz)).trans
        (mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg (norm_nonneg _) _))

  have hfst (p q : E) : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have hsnd (p q : E) : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  have hdist (p q : E) : jointDist (P p) (P q) ≤ 2 * dist p q := by
    change |‖p.1‖ - ‖q.1‖| + ‖p.2 - q.2‖ ≤ 2 * dist p q
    rw [two_mul]
    exact add_le_add ((abs_norm_sub_norm_le p.1 q.1).trans (hfst p q)) (hsnd p q)
  have hdist_two (p q : E) : dist p q ≤ 2 * dist p q := by
    rw [two_mul]
    exact le_add_of_nonneg_right dist_nonneg
  have hzero_left (p q : E) (hq : q ∈ D) (hz : p.1 = 0) :
      ‖b p - b q‖ ≤ (K : ℝ) * (2 * dist p q) ^ (α : ℝ) := by
    have hqnorm : ‖q.1‖ ≤ dist p q := by
      simpa only [hz, zero_sub, norm_neg] using hfst p q
    rw [hb_zero p hz, zero_sub, norm_neg]
    exact (hsize q hq).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hqnorm.trans (hdist_two p q)) hα0) hK)
  have hdiff (p q : E) (hp : p ∈ D) (hq : q ∈ D) :
      ‖b p - b q‖ ≤ (K : ℝ) * (2 * dist p q) ^ (α : ℝ) := by
    by_cases hpz : p.1 = 0
    · exact hzero_left p q hq hpz
    by_cases hqz : q.1 = 0
    · simpa only [norm_sub_rev (b q) (b p), dist_comm q p] using
        hzero_left q p hp hqz
    rw [hb_off p hpz, hb_off q hqz]
    calc
      _ ≤ ((K : ℝ) / ((k : ℝ) - 1)) * jointDist (P p) (P q) ^ (α : ℝ) :=
        hBjoint (P p) (hP p hp hpz) (P q) (hP q hq hqz)
      _ ≤ (K : ℝ) * jointDist (P p) (P q) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg (hjoint_nonneg _ _) _)
      _ ≤ (K : ℝ) * (2 * dist p q) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hjoint_nonneg _ _) (hdist p q) hα0) hK

  refine ⟨?_, hsize⟩
  intro p hp q hq
  have htwo : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hαle)
  have hcoef : (((2 : ℝ≥0) * K : ℝ≥0) : ℝ) = 2 * (K : ℝ) := by simp
  have hmetric :
      dist (b p) (b q) ≤ (((2 : ℝ≥0) * K : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
    rw [dist_eq_norm (b p) (b q), hcoef]
    calc
      _ ≤ (K : ℝ) * (2 * dist p q) ^ (α : ℝ) := hdiff p q hp hq
      _ ≤ 2 * (K : ℝ) * dist p q ^ (α : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, ← mul_assoc,
          mul_comm (2 : ℝ) (K : ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo hK)
          (Real.rpow_nonneg dist_nonneg _)
  have hcoef_nonneg : (0 : ℝ) ≤ (((2 : ℝ≥0) * K : ℝ≥0) : ℝ) :=
    NNReal.coe_nonneg _
  have hdist_nonneg : 0 ≤ dist p q := dist_nonneg
  have hrpow :
      ENNReal.ofReal (dist p q ^ (α : ℝ)) =
        ENNReal.ofReal (dist p q) ^ (α : ℝ) := by
    first
    | exact ENNReal.ofReal_rpow_of_nonneg hdist_nonneg hα0
    | exact (ENNReal.ofReal_rpow_of_nonneg hdist_nonneg hα0).symm
  have he := ENNReal.ofReal_le_ofReal hmetric
  rw [ENNReal.ofReal_mul hcoef_nonneg, ENNReal.ofReal_coe_nnreal, hrpow] at he
  simpa only [edist_dist] using he

end Schauder
