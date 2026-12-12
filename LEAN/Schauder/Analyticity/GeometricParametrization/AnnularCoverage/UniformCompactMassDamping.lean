import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A positive continuous damping from uniform bounds on compact balls -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {X I : Type*} [NormedAddCommGroup X]

private noncomputable def compactMassCutoff (n : ℕ) (x : X) : ℝ :=
  max 0 (min 1 (n + 1 - ‖x‖))

private theorem compactMassCutoff_eq_one {n : ℕ} {x : X} (hx : ‖x‖ ≤ n) :
    compactMassCutoff n x = 1 := by
  rw [compactMassCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem compactMassCutoff_eq_zero {n : ℕ} {x : X} (hx : (n : ℝ) + 1 ≤ ‖x‖) :
    compactMassCutoff n x = 0 := by
  rw [compactMassCutoff, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))]

variable [MeasurableSpace X] [BorelSpace X]

/-- A uniform finite mass bound on each closed ball gives a positive continuous damping
whose weighted measures have uniformly bounded total mass and uniformly vanishing tails. -/
theorem exists_positive_continuous_damping_of_uniform_closedBall_mass (μ : I → Measure X)
    (M : ℕ → ℝ≥0∞) (hM : ∀ n, M n ≠ ∞)
    (hBound : ∀ i (n : ℕ), μ i (closedBall 0 ((n : ℝ) + 1)) ≤ M n) :
    ∃ (w : X → ℝ) (C : ℝ≥0∞), Continuous w ∧ (∀ x, 0 < w x) ∧ C < ∞ ∧
      (∀ i, (μ i).withDensity (fun x => ENNReal.ofReal (w x)) univ ≤ C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ i,
        (μ i).withDensity (fun x => ENNReal.ofReal (w x)) (closedBall 0 R)ᶜ ≤ ε := by
  let b (n : ℕ) : ℝ := (1 / 2) ^ n
  let a (n : ℕ) : ℝ := b n / (1 + (M n).toReal)
  let f (n : ℕ) (x : X) := a n * compactMassCutoff n x
  let w (x : X) := ∑' n, f n x
  let g (n : ℕ) := ENNReal.ofReal (b n)
  have hb (n : ℕ) : 0 < b n := by positivity
  have ha (n : ℕ) : 0 < a n := by positivity
  have hnon (n : ℕ) (x : X) : 0 ≤ f n x := mul_nonneg (ha n).le (le_max_left _ _)
  have hfcont (n : ℕ) : Continuous (f n) := by unfold f compactMassCutoff; fun_prop
  have ha_le (n : ℕ) : a n ≤ b n := by
    exact div_le_self (hb n).le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hf_le (n : ℕ) (x : X) : f n x ≤ a n := by
    have hcut : compactMassCutoff n x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    simpa only [f, mul_one] using mul_le_mul_of_nonneg_left hcut (ha n).le
  have hnorm (n : ℕ) (x : X) : ‖f n x‖ ≤ b n := by
    rw [Real.norm_of_nonneg (hnon n x)]
    exact (hf_le n x).trans (ha_le n)
  have hb_sum : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf_sum (x : X) : Summable (fun n => f n x) := Summable.of_norm_bounded hb_sum (fun n => hnorm n x)
  have hw_cont : Continuous w := continuous_tsum hfcont hb_sum hnorm
  have hw_pos (x : X) : 0 < w x := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    have hp : f n x = a n := by simp only [f, compactMassCutoff_eq_one hn, mul_one]
    exact (hp ▸ ha n).trans_le ((hf_sum x).le_tsum n (fun j _ => hnon j x))
  have hg_fin : (∑' n, g n) ≠ ∞ := by
    rw [show (∑' n, g n) = ENNReal.ofReal (∑' n, b n) from
      (ENNReal.ofReal_tsum_of_nonneg (fun n => (hb n).le) hb_sum).symm]
    exact ENNReal.ofReal_ne_top
  have hswap (ν : Measure X) :
      (∫⁻ x, ENNReal.ofReal (w x) ∂ν) = ∑' n, ∫⁻ x, ENNReal.ofReal (f n x) ∂ν := by
    simp_rw [w, ENNReal.ofReal_tsum_of_nonneg (fun n => hnon n _) (hf_sum _)]
    exact lintegral_tsum (fun n => (ENNReal.continuous_ofReal.comp (hfcont n)).aemeasurable)
  have hTerm (i : I) (n : ℕ) : (∫⁻ x, ENNReal.ofReal (f n x) ∂μ i) ≤ g n := by
    let K := closedBall (0 : X) ((n : ℝ) + 1)
    have hle (x : X) : ENNReal.ofReal (f n x) ≤ K.indicator (fun _ => ENNReal.ofReal (a n)) x := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (hf_le n x)
      · rw [indicator_of_notMem hx]
        have hdist : (n : ℝ) + 1 ≤ ‖x‖ := le_of_lt (by simpa only [K, mem_closedBall, dist_zero_right, not_le] using hx)
        simp only [f, compactMassCutoff_eq_zero hdist, mul_zero, ENNReal.ofReal_zero, le_refl]
    calc
      _ ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal (a n)) x ∂μ i := lintegral_mono hle
      _ = ENNReal.ofReal (a n) * μ i K := lintegral_indicator_const measurableSet_closedBall _
      _ ≤ ENNReal.ofReal (a n) * M n := mul_le_mul' le_rfl (hBound i n)
      _ ≤ g n := by
        rw [← ENNReal.ofReal_toReal (hM n), ← ENNReal.ofReal_mul (ha n).le]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [a, g]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith only [hb n]
  refine ⟨w, ∑' n, g n, hw_cont, hw_pos, lt_top_iff_ne_top.mpr hg_fin, ?_, ?_⟩
  · intro i
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hswap]
    exact tsum_le_tsum (hTerm i)
  · intro ε hε
    have hTail := ENNReal.tendsto_tsum_compl_atTop_zero hg_fin
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hTail.eventually_lt_const hε)
    let R : ℝ := (K.sup (fun n => n + 1) : ℕ)
    refine ⟨R, fun i => ?_⟩
    let S := (closedBall (0 : X) R)ᶜ
    rw [withDensity_apply _ measurableSet_closedBall.compl, hswap]
    let q (n : ℕ) := ∫⁻ x, ENNReal.ofReal (f n x) ∂(μ i).restrict S
    have hq (n : ℕ) (hn : n ∈ K) : q n = 0 := by
      have hnR : (n : ℝ) + 1 ≤ R := by
        dsimp only [R]
        exact_mod_cast Finset.le_sup (f := fun j : ℕ => j + 1) hn
      have hzero : (fun x => ENNReal.ofReal (f n x)) =ᵐ[(μ i).restrict S] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
        have hxR : R ≤ ‖x‖ := le_of_lt (by simpa only [S, Set.mem_compl_iff, mem_closedBall,
          dist_zero_right, not_le] using hx)
        simp only [f, compactMassCutoff_eq_zero (hnR.trans hxR), mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
      simp only [q, lintegral_congr_ae hzero, Pi.zero_apply, lintegral_zero]
    have hsub : (∑' n, q n) = ∑' n : {n // n ∉ K}, q n := by
      rw [← sum_add_tsum_compl K q, Finset.sum_eq_zero hq, zero_add]
      rfl
    change (∑' n, q n) ≤ ε
    rw [hsub]
    have hq_le (n : {n // n ∉ K}) : q n ≤ g n :=
      (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans (hTerm i n)
    exact (tsum_le_tsum hq_le).trans (hK K le_rfl).le

end Schauder.Analyticity
