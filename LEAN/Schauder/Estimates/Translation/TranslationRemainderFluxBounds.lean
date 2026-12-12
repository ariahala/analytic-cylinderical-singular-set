import Schauder.PDE.Radial.Flux.RadialFluxPrimitiveHolder
import Schauder.PDE.Radial.Lifting.RadialHolderLift
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

namespace Schauder

open MeasureTheory
open scoped ENNReal NNReal

/-- The lifted translation-remainder flux has bounded Hölder coordinate fields,
with a constant independent of the target dimension. -/
theorem translation_remainder_radialFlux_bounds
    (k n : ℕ) (hk : 2 ≤ k) (_hn : 1 ≤ n)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ), 1 ≤ m → ∀ (K : ℝ≥0) (g : Point n → Vec (k + m)),
      cylHolder α 1 g ≤ (K : ℝ≥0∞) →
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 g y 0) →
      let D : Set (Vec k × Vec n) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
      let A : Fin k → (Vec k × Vec n) → Vec (k + m) := fun i p =>
        if ‖p.1‖ = 0 then 0 else
          (p.1 i / ‖p.1‖) •
            (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖p.1‖, p.2))
      ∀ i : Fin k, HolderOnWith (C * K) α (A i) D ∧
        ∀ p ∈ D, ‖A i p‖ ≤ ((C * K : ℝ≥0) : ℝ) := by
  refine ⟨6, ?_⟩
  intro m _hm K g hg hspine D A i
  have hα0 : 0 ≤ (α : ℝ) := α.coe_nonneg
  have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hfin : cylHolder α 1 g < ⊤ := hg.trans_lt (by simp)
  have hreal : (cylHolder α 1 g).toReal ≤ (K : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (by simp) hg
  have hinc (p : Point n) (hp : p ∈ cylinder n 1)
      (q : Point n) (hq : q ∈ cylinder n 1) :
      ‖g p - g q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ) := by
    have hdist : 0 ≤ jointDist p q := by
      unfold jointDist
      exact add_nonneg (abs_nonneg _) (norm_nonneg _)
    exact (norm_sub_le_cylHolder_mul_on hfin hp hq).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg hdist _))

  let B (r : ℝ) (y : Vec n) : Vec (k + m) :=
    ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (k - 2) • g (s * r, y)
  -- The primitive helper passes the forcing increment to the zero spine trace
  -- before integrating against the radial weight.
  obtain ⟨hBrad, hBjoint⟩ :=
    radialFluxPrimitive_joint_bounds k n (k + m) hk α hα hα1
      1 zero_lt_one K g hinc hspine
  have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 1 ≤ (k : ℝ) - 1 := by linarith only [hkreal]
  have hmass : (K : ℝ) / ((k : ℝ) - 1) ≤ (K : ℝ) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hden)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hK
  have hB_interval (r : ℝ) (y : Vec n) :
      (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * r, y)) = B r y :=
    intervalIntegral.integral_of_le zero_le_one

  let b (r : ℝ) (y : Vec n) : Vec (k + m) := if r = 0 then 0 else B r y
  have hb0 (y : Vec n) (_hy : y ∈ Metric.ball (0 : Vec n) 1) : b 0 y = 0 := by
    simp only [b, if_pos rfl]
  have hbsize (r : ℝ) (hr : r ∈ Set.Ico 0 1)
      (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1) :
      ‖b r y‖ ≤ (K : ℝ) * r ^ (α : ℝ) := by
    by_cases h : r = 0
    · rw [show b r y = 0 by simp only [b, if_pos h], norm_zero]
      exact mul_nonneg hK (Real.rpow_nonneg hr.1 _)
    · have hp : (r, y) ∈ cylinder n 1 :=
        ⟨⟨lt_of_le_of_ne hr.1 (Ne.symm h), hr.2⟩, hy⟩
      rw [show b r y = B r y by simp only [b, if_neg h]]
      exact (hBrad (r, y) hp).trans
        (mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg hr.1 _))
  have hbzero_left (s : ℝ) (hs : s ∈ Set.Ico 0 1)
      (y w : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1)
      (hw : w ∈ Metric.ball (0 : Vec n) 1) :
      ‖b 0 y - b s w‖ ≤ (K : ℝ) * (|0 - s| + ‖y - w‖) ^ (α : ℝ) := by
    rw [hb0 y hy, zero_sub, norm_neg, zero_sub, abs_neg, abs_of_nonneg hs.1]
    exact (hbsize s hs w hw).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1 (le_add_of_nonneg_right (norm_nonneg _)) hα0) hK)
  have hbjoint (r : ℝ) (hr : r ∈ Set.Ico 0 1) (s : ℝ) (hs : s ∈ Set.Ico 0 1)
      (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1)
      (w : Vec n) (hw : w ∈ Metric.ball (0 : Vec n) 1) :
      ‖b r y - b s w‖ ≤ (K : ℝ) * (|r - s| + ‖y - w‖) ^ (α : ℝ) := by
    by_cases hr0 : r = 0
    · subst r
      exact hbzero_left s hs y w hy hw
    by_cases hs0 : s = 0
    · subst s
      rw [norm_sub_rev (b r y) (b 0 w), abs_sub_comm r 0, norm_sub_rev y w]
      exact hbzero_left r hr w y hw hy
    have hp : (r, y) ∈ cylinder n 1 :=
      ⟨⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩, hy⟩
    have hq : (s, w) ∈ cylinder n 1 :=
      ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩, hw⟩
    have hbound := hBjoint (r, y) hp (s, w) hq
    change ‖B r y - B s w‖ ≤
      ((K : ℝ) / ((k : ℝ) - 1)) * (|r - s| + ‖y - w‖) ^ (α : ℝ) at hbound
    simp only [b, if_neg hr0, if_neg hs0]
    exact hbound.trans (mul_le_mul_of_nonneg_right hmass
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))

  let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
  have hL_apply (x : Vec k) : L x = x i := rfl
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one (fun x => ?_)
    simpa only [hL_apply, one_mul] using PiLp.norm_apply_le x i
  have hA (p : Vec k × Vec n) : A i p = (L p.1 / ‖p.1‖) • b ‖p.1‖ p.2 := by
    by_cases h : ‖p.1‖ = 0
    · simp only [A, h, if_true, div_zero, zero_smul]
    · simp only [A, b, h, if_false, hL_apply, hB_interval]
  have hball {y : Vec n} (hy : ‖y‖ < 1) : y ∈ Metric.ball (0 : Vec n) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hcoef : (((6 : ℝ≥0) * K : ℝ≥0) : ℝ) = 6 * (K : ℝ) := by simp
  constructor
  · intro p hp q hq
    have hlift :
        ‖A i p - A i q‖ ≤
          3 * (K : ℝ) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) ^ (α : ℝ) := by
      rw [hA p, hA q]
      exact radial_holder_lift zero_lt_one hK hα0 hαle b hb0 hbjoint
        L hL p.1 q.1 hp.1 hq.1 p.2 q.2 (hball hp.2) (hball hq.2)
    have hsum : ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤ 2 * dist p q := by
      rw [Prod.dist_eq, dist_eq_norm p.1 q.1, dist_eq_norm p.2 q.2, two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have htwo : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hαle)
    have hmetric :
        dist (A i p) (A i q) ≤ (((6 : ℝ≥0) * K : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
      rw [dist_eq_norm (A i p) (A i q), hcoef]
      calc
        _ ≤ 3 * (K : ℝ) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) ^ (α : ℝ) := hlift
        _ ≤ 3 * (K : ℝ) * (2 * dist p q) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum hα0)
            (mul_nonneg (by norm_num) hK)
        _ ≤ 6 * (K : ℝ) * dist p q ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, ← mul_assoc]
          have hc : 3 * (K : ℝ) * (2 : ℝ) ^ (α : ℝ) ≤ 6 * (K : ℝ) := calc
            _ ≤ 3 * (K : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left htwo (mul_nonneg (by norm_num) hK)
            _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _)
    have hcoef_nonneg : (0 : ℝ) ≤ (((6 : ℝ≥0) * K : ℝ≥0) : ℝ) :=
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
  · intro p hp
    by_cases h : ‖p.1‖ = 0
    · simp only [A, if_pos h, norm_zero]
      exact NNReal.coe_nonneg _
    · have hr : 0 < ‖p.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have hcoord : |L p.1 / ‖p.1‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hr]
        apply (div_le_iff₀ hr).2
        simpa only [hL_apply, one_mul, ← Real.norm_eq_abs] using
          PiLp.norm_apply_le p.1 i
      have hrad : ‖b ‖p.1‖ p.2‖ ≤ (K : ℝ) := calc
        _ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) :=
          hbsize ‖p.1‖ ⟨hr.le, hp.1⟩ p.2 (hball hp.2)
        _ ≤ (K : ℝ) := by
          have hpow : ‖p.1‖ ^ (α : ℝ) ≤ 1 := by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow hr.le hp.1.le hα0
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hK
      rw [hA, norm_smul, Real.norm_eq_abs, hcoef]
      calc
        _ ≤ 1 * ‖b ‖p.1‖ p.2‖ := mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
        _ ≤ (K : ℝ) := by simpa only [one_mul] using hrad
        _ ≤ 6 * (K : ℝ) := by linarith only [hK]

end Schauder
