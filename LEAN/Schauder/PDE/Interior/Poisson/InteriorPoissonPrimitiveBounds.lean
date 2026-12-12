import Schauder.PDE.Interior.InteriorWeakDivergenceSchauder

namespace Schauder

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

private theorem poissonPrimitive_holder_pair_iff {D E : Type*}
    [NormedAddCommGroup D] [NormedAddCommGroup E]
    (L α : ℝ≥0) (F : D → E) (x y : D) :
    edist (F x) (F y) ≤ (L : ℝ≥0∞) * edist x y ^ (α : ℝ) ↔
      ‖F x - F y‖ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
  simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm]

private theorem poissonPrimitive_norm_intervalIntegral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {C : ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..1, f s‖ ≤ C := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ : μ univ = 1 := by
    norm_num [μ, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioc]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem (μ := volume) measurableSet_Ioc
  have hbound : ∀ᵐ s ∂μ, ‖f s‖ ≤ C := by
    filter_upwards [hmem] with s hs
    exact hf s ⟨hs.1.le, hs.2⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa only [Measure.real_def, hμ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const hbound)

/-- The directional primitive on the unit ball has quantitative size and
Hölder bounds that do not depend on the target space. -/
theorem poisson_directionalPrimitive_unitBall_bounds {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (F : EuclideanSpace ℝ (Fin d) → E) (M H α : ℝ≥0)
    (hα : 0 < α) (hα₁ : α < 1)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖F x‖ ≤ (M : ℝ))
    (hF : HolderOnWith H α F (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let T (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) := x - ((1 - s) * ⟪x, e⟫_ℝ) • e
    let P (x : EuclideanSpace ℝ (Fin d)) := ⟪x, e⟫_ℝ • (∫ s in (0 : ℝ)..1, F (T s x))
    (∀ x ∈ B, ‖P x‖ ≤ (M : ℝ)) ∧ HolderOnWith (2 * M + H) α P B := by
  let D := EuclideanSpace ℝ (Fin d)
  let B := Metric.ball (0 : D) 1
  let T (s : ℝ) (x : D) := x - ((1 - s) * ⟪x, e⟫_ℝ) • e
  let I (x : D) := ∫ s in (0 : ℝ)..1, F (T s x)
  let P (x : D) := ⟪x, e⟫_ℝ • I x
  change (∀ x ∈ B, ‖P x‖ ≤ (M : ℝ)) ∧ HolderOnWith (2 * M + H) α P B
  have hsq (s : ℝ) (v : D) :
      ‖T s v‖ ^ 2 = ‖v‖ ^ 2 - (1 - s ^ 2) * ⟪v, e⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (T s v)]
    simp only [T, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq e, he,
      real_inner_comm e v]
    ring
  have hcontract {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : D) : ‖T s v‖ ≤ ‖v‖ := by
    have hs₂ : 0 ≤ 1 - s ^ 2 :=
      sub_nonneg.mpr (by simpa only [one_pow] using
        (pow_le_pow_left₀ hs.1 hs.2 2))
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsq]
    exact sub_le_self _ (mul_nonneg hs₂ (sq_nonneg _))
  have hnorm {x : D} (hx : x ∈ B) : ‖x‖ < 1 := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hx
  have hmaps {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : D} (hx : x ∈ B) :
      T s x ∈ B := by
    change dist (T s x) 0 < 1
    rw [dist_zero_right]
    exact (hcontract hs x).trans_lt (hnorm hx)
  have hTsub (s : ℝ) (x y : D) : T s x - T s y = T s (x - y) := by
    simp only [T, inner_sub_left, mul_sub, sub_smul]
    abel
  have hdist {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x y : D) :
      dist (T s x) (T s y) ≤ dist x y := by
    simpa only [dist_eq_norm, hTsub] using hcontract hs (x - y)
  have hFcont : ContinuousOn F B := by
    first
    | exact hF.continuousOn (ne_of_gt hα)
    | exact hF.continuousOn hα
  have hInt (x : D) (hx : x ∈ B) :
      IntervalIntegrable (fun s => F (T s x)) volume 0 1 := by
    have hTcont : Continuous (fun s : ℝ => T s x) :=
      continuous_const.sub
        (((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hFcont.comp hTcont.continuousOn (fun _ hs => hmaps hs hx)
  have hI (x : D) (hx : x ∈ B) : ‖I x‖ ≤ (M : ℝ) :=
    poissonPrimitive_norm_intervalIntegral_le (fun _ hs => hM _ (hmaps hs hx))
  have hIdiff (x y : D) (hx : x ∈ B) (hy : y ∈ B) :
      ‖I x - I y‖ ≤ (H : ℝ) * dist x y ^ (α : ℝ) := by
    change ‖(∫ s in (0 : ℝ)..1, F (T s x)) - (∫ s in (0 : ℝ)..1, F (T s y))‖ ≤ _
    rw [← intervalIntegral.integral_sub (hInt x hx) (hInt y hy)]
    apply poissonPrimitive_norm_intervalIntegral_le
    intro s hs
    exact ((poissonPrimitive_holder_pair_iff H α F (T s x) (T s y)).1
      (hF (T s x) (hmaps hs hx) (T s y) (hmaps hs hy))).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist hs x y) α.coe_nonneg) H.coe_nonneg)
  have hinner (v : D) : ‖⟪v, e⟫_ℝ‖ ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs, he, mul_one] using abs_real_inner_le_norm v e
  have hinnerOne (x : D) (hx : x ∈ B) : ‖⟪x, e⟫_ℝ‖ ≤ 1 :=
    (hinner x).trans (hnorm hx).le
  have hdistPower (x y : D) (hx : x ∈ B) (hy : y ∈ B) :
      dist x y ≤ 2 * dist x y ^ (α : ℝ) := by
    by_cases hxy : dist x y ≤ 1
    · have hαReal : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
      have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy α.coe_nonneg hαReal
      nlinarith only [hp, Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) (α : ℝ)]
    · have hd : dist x y ≤ 2 := by
        rw [dist_eq_norm]
        exact (norm_sub_le x y).trans (by linarith only [hnorm hx, hnorm hy])
      have hp : 1 ≤ dist x y ^ (α : ℝ) :=
        Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) α.coe_nonneg
      linarith only [hd, hp]
  constructor
  · intro x hx
    change ‖⟪x, e⟫_ℝ • I x‖ ≤ (M : ℝ)
    rw [norm_smul]
    exact (mul_le_mul (hinnerOne x hx) (hI x hx) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · intro x hx y hy
    apply (poissonPrimitive_holder_pair_iff (2 * M + H) α P x y).2
    have hdiff : P x - P y =
        (⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ) • I x + ⟪y, e⟫_ℝ • (I x - I y) := by
      dsimp only [P]
      rw [sub_smul, smul_sub]
      abel
    have hinnerDiff : ‖⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ‖ ≤ dist x y := by
      rw [← inner_sub_left, dist_eq_norm]
      exact hinner (x - y)
    rw [hdiff]
    calc
      _ ≤ ‖⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ‖ * ‖I x‖ +
          ‖⟪y, e⟫_ℝ‖ * ‖I x - I y‖ := by
        simpa only [norm_smul] using norm_add_le
          ((⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ) • I x) (⟪y, e⟫_ℝ • (I x - I y))
      _ ≤ (2 * dist x y ^ (α : ℝ)) * (M : ℝ) +
          1 * ((H : ℝ) * dist x y ^ (α : ℝ)) :=
        add_le_add
          (mul_le_mul (hinnerDiff.trans (hdistPower x y hx hy)) (hI x hx)
            (norm_nonneg _) (by positivity))
          (mul_le_mul (hinnerOne y hy) (hIdiff x y hx hy) (norm_nonneg _) zero_le_one)
      _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
        ring

end Schauder
