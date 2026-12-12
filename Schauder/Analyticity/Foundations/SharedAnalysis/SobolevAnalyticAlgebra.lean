import Batteries.Tactic.OpenPrivate
import Schauder.Analyticity.Foundations.SharedAnalysis.BilinearPowerSeries
import Schauder.Analyticity.Foundations.SharedAnalysis.SobolevReciprocal
import Schauder.Analyticity.Foundations.SharedAnalysis.SobolevSquareRoot

/-! # Analytic scalar functions of elements of the Sobolev algebra -/

namespace Schauder.Analyticity

open Filter MeasureTheory Module TemperedDistribution BesselPotentialSpace
open scoped BesselPotentialSpace Distributions ENNReal NNReal SchwartzMap Topology

open private reciprocalCoeff norm_reciprocalCoeff hasSum_reciprocalSubOne from
  Schauder.Analyticity.Foundations.SharedAnalysis.SobolevReciprocal
open private norm_choose_half_le_one hasSum_halfPowerSubOne from
  Schauder.Analyticity.Foundations.SharedAnalysis.SobolevSquareRoot

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ}

/-- Lift scalar coefficients to the pointwise product of Sobolev functions. -/
noncomputable def sobolevPowerSeries (hs : finrank ℝ E < 2 * s) (a : ℕ → ℂ) :
    FormalMultilinearSeries ℂ H^{s}(E) H^{s}(E) :=
  bilinearPowerSeries (BesselPotentialSpace.mulCLM hs) a

private theorem ae_toLp_bilinearPowerCoeff_succ (hs : finrank ℝ E < 2 * s)
    (h₀ : 0 ≤ s) (u : H^{s}(E)) (n : ℕ) :
    ∀ᵐ x ∂volume,
      (inclusion h₀ (bilinearPowerCoeff (BesselPotentialSpace.mulCLM hs) (n + 1)
        (fun _ => u))).toLp x = ((inclusion h₀ u).toLp x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ∀ᵐ x ∂volume,
      (inclusion h₀ (bilinearPowerCoeff (BesselPotentialSpace.mulCLM hs) (n + 2)
        (fun _ => u))).toLp x = ((inclusion h₀ u).toLp x) ^ (n + 2)
    simp only [bilinearPowerCoeff_succ_succ_apply]
    filter_upwards [coeFn_toLp_inclusion_mulCLM hs h₀ u
      (bilinearPowerCoeff (BesselPotentialSpace.mulCLM hs) (n + 1) (fun _ => u)), ih]
      with x hx hp
    rw [hx, hp]
    exact (pow_succ' _ (n + 1)).symm

/-- On a ball of convergence, the Sobolev sum has the pointwise scalar sum
as its representative whenever the latter converges almost everywhere. -/
theorem ae_eq_sobolevPowerSeries_sum (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {a : ℕ → ℂ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall (sobolevPowerSeries hs a).sum (sobolevPowerSeries hs a) 0 r)
    {u : H^{s}(E)} (hu : u ∈ Metric.eball 0 r) {Q : ℂ → ℂ}
    (hQ : ∀ᵐ x ∂volume,
      HasSum (fun n => a n * ((inclusion h₀ u).toLp x) ^ (n + 1)) (Q ((inclusion h₀ u).toLp x))) :
    ⇑(inclusion h₀ ((sobolevPowerSeries hs a).sum u)).toLp =ᵐ[volume]
      fun x => Q ((inclusion h₀ u).toLp x) := by
  let w (n : ℕ) := bilinearPowerCoeff (BesselPotentialSpace.mulCLM hs) (n + 1) (fun _ => u)
  have hFull : HasSum (fun n => sobolevPowerSeries hs a n (fun _ => u))
      ((sobolevPowerSeries hs a).sum u) := by
    simpa only [zero_add] using h.hasSum hu
  have hsum : HasSum (fun n => a n • w n) ((sobolevPowerSeries hs a).sum u) := by
    simpa only [sobolevPowerSeries, bilinearPowerSeries_zero, bilinearPowerSeries_succ,
      zero_apply, smul_apply, Finset.sum_range_one, sub_zero, w] using
      (hasSum_nat_add_iff' 1).2 hFull
  let d (n : ℕ) := (inclusion h₀ (w n)).toLp
  have hd (n : ℕ) : MemSobolev s 2 (d n : 𝓢'(E, ℂ)) := memSobolev_toLp_inclusion h₀ (w n)
  have hdEq (n : ℕ) : (hd n).toBesselPotentialSpace = w n :=
    toBesselPotentialSpace_memSobolev_toLp_inclusion h₀ (w n)
  obtain ⟨g,hg,hgEq,hgAe⟩ := TemperedDistribution.exists_toBesselPotentialSpace_eq_tsum_and_ae_tendsto
    hs hd (a := a) (by simpa only [hdEq] using hsum.summable)
  have hgH : hg.toBesselPotentialSpace = (sobolevPowerSeries hs a).sum u := by
    simpa only [hdEq, hsum.tsum_eq] using hgEq
  have hgLp := toLp_inclusion_toBesselPotentialSpace h₀ hg rfl
  rw [hgH] at hgLp
  rw [hgLp]
  have hdAe : ∀ᵐ x ∂volume, ∀ n : ℕ, d n x = ((inclusion h₀ u).toLp x) ^ (n + 1) :=
    ae_all_iff.2 (ae_toLp_bilinearPowerCoeff_succ hs h₀ u)
  filter_upwards [hgAe,hdAe,hQ] with x hgx hdx hQx
  exact tendsto_nhds_unique (by simpa only [hdx, smul_eq_mul] using hgx) hQx.tendsto_sum_nat

/-- Bounded coefficients of a scalar series on the unit disk lift to a
Sobolev power series on a positive ball, with the original pointwise values
almost everywhere. -/
theorem exists_sobolevPowerSeriesOnBall_of_coeff_le_one (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (a : ℕ → ℂ) {Q : ℂ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hQ : ∀ z, ‖z‖ < 1 → HasSum (fun n => a n * z ^ (n + 1)) (Q z)) :
    ∃ r : ℝ≥0, 0 < r ∧
      HasFPowerSeriesOnBall (sobolevPowerSeries hs a).sum (sobolevPowerSeries hs a) 0 (r : ℝ≥0∞) ∧
      ∀ u ∈ Metric.eball (0 : H^{s}(E)) (r : ℝ≥0∞),
        ⇑(inclusion h₀ ((sobolevPowerSeries hs a).sum u)).toLp =ᵐ[volume]
          fun x => Q ((inclusion h₀ u).toLp x) := by
  let B := BesselPotentialSpace.mulCLM hs
  obtain ⟨Cs,hCs,hEmb⟩ := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := ℂ) hs
  let K := max 1 (max ‖B‖ Cs)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  let r : ℝ≥0 := ⟨(2 * K)⁻¹, by positivity⟩
  have hr : 0 < r := by change 0 < (2 * K)⁻¹; positivity
  have hKr : K * (r : ℝ) = 1 / 2 := by
    change K * (2 * K)⁻¹ = 1 / 2
    field_simp [hK.ne']
  have hB : ‖B‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCsK : Cs ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hBr : ‖B‖ * (r : ℝ) < 1 :=
    ((mul_le_mul_of_nonneg_right hB r.coe_nonneg).trans_eq hKr).trans_lt (by norm_num)
  have hP : HasFPowerSeriesOnBall (sobolevPowerSeries hs a).sum (sobolevPowerSeries hs a) 0 (r : ℝ≥0∞) :=
    hasFPowerSeriesOnBall_bilinearPowerSeries B a hr
      ((summable_geometric_of_lt_one (by positivity) hBr).of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_of_le_one_left (by positivity) (ha n)))
  refine ⟨r,hr,hP,?_⟩
  intro u hu
  apply ae_eq_sobolevPowerSeries_sum hs h₀ hP hu
  have hu' := hu
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (show 0 < (r : ℝ) from hr)] at hu'
  filter_upwards [hEmb (memSobolev_toLp_inclusion h₀ u)] with x hx
  rw [toBesselPotentialSpace_memSobolev_toLp_inclusion] at hx
  apply hQ
  exact (hx.trans (((mul_le_mul hCsK hu'.le (norm_nonneg _) hK.le).trans_eq hKr))).trans_lt (by norm_num)

/-- The reciprocal increment is represented by an analytic map of the
Sobolev algebra on a ball about zero. -/
theorem exists_sobolev_reciprocal_analyticOnNhd (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ (r : ℝ≥0) (F : H^{s}(E) → H^{s}(E)), 0 < r ∧
      AnalyticOnNhd ℂ F (Metric.eball 0 (r : ℝ≥0∞)) ∧
      ∀ u ∈ Metric.eball 0 (r : ℝ≥0∞), ⇑(inclusion h₀ (F u)).toLp =ᵐ[volume]
        fun x => (1 + (inclusion h₀ u).toLp x)⁻¹ - 1 := by
  obtain ⟨r,hr,h,he⟩ := exists_sobolevPowerSeriesOnBall_of_coeff_le_one hs h₀ reciprocalCoeff
    (fun n => (norm_reciprocalCoeff n).le) (fun _ => hasSum_reciprocalSubOne)
  exact ⟨r,(sobolevPowerSeries hs reciprocalCoeff).sum,hr,h.analyticOnNhd,he⟩

/-- The principal square-root increment is represented by an analytic map
of the Sobolev algebra on a ball about zero. -/
theorem exists_sobolev_halfPower_analyticOnNhd (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ (r : ℝ≥0) (F : H^{s}(E) → H^{s}(E)), 0 < r ∧
      AnalyticOnNhd ℂ F (Metric.eball 0 (r : ℝ≥0∞)) ∧
      ∀ u ∈ Metric.eball 0 (r : ℝ≥0∞), ⇑(inclusion h₀ (F u)).toLp =ᵐ[volume]
        fun x => (1 + (inclusion h₀ u).toLp x) ^ (1 / 2 : ℂ) - 1 := by
  obtain ⟨r,hr,h,he⟩ := exists_sobolevPowerSeriesOnBall_of_coeff_le_one hs h₀
    (fun n => Ring.choose (1 / 2 : ℂ) (n + 1)) (fun n => norm_choose_half_le_one (n + 1))
    (fun _ => hasSum_halfPowerSubOne)
  exact ⟨r,(sobolevPowerSeries hs (fun n => Ring.choose (1 / 2 : ℂ) (n + 1))).sum,hr,h.analyticOnNhd,he⟩

end Schauder.Analyticity
