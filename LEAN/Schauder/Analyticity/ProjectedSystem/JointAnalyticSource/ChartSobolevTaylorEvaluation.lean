import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra

/-! # Evaluating products and finite-coordinate Taylor coefficients on a chart -/

namespace Schauder.Analyticity

open BesselPotentialSpace MeasureTheory Module
open scoped BesselPotentialSpace ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ}

/-- Above the Sobolev algebra threshold, evaluation of the continuous
representative preserves multiplication at every point of the chart. -/
theorem chartBesselPointEvalL_mulCLM (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (x : E) (u v : H^{s}(E)) :
    chartBesselPointEvalL hs h₀ x (mulCLM hs u v) =
      chartBesselPointEvalL hs h₀ x u * chartBesselPointEvalL hs h₀ x v := by
  have h := coeFn_toLp_inclusion_mulCLM hs h₀ u v
  simp only [toLp_inclusion] at h
  have hrep : (chartBesselContinuousRep hs h₀ (mulCLM hs u v) : E → ℂ) =ᵐ[volume]
      (fun z => chartBesselContinuousRep hs h₀ u z * chartBesselContinuousRep hs h₀ v z) := by
    filter_upwards [h, ae_chartBesselContinuousRep hs h₀ (mulCLM hs u v),
      ae_chartBesselContinuousRep hs h₀ u, ae_chartBesselContinuousRep hs h₀ v] with z hprod hmul hu hv
    rw [← hmul, hprod, hu, hv]
  exact congrFun (Measure.eq_of_ae_eq hrep (chartBesselContinuousRep hs h₀ (mulCLM hs u v)).continuous
    ((chartBesselContinuousRep hs h₀ u).continuous.mul (chartBesselContinuousRep hs h₀ v).continuous)) x

variable {ι P F : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluating a multilinear Taylor term on one finite linear combination
in every slot expands into the sum over all coordinate choices. The formula
includes the constant term, where there is exactly one empty choice. -/
theorem multilinear_diag_sum_eq_coordinate_sum {n : ℕ} (p : ContinuousMultilinearMap ℝ
    (fun _ : Fin n => P) F) (e : ι → P) (u : ι → ℝ) :
    p (fun _ => ∑ i, u i • e i) =
      ∑ w : Fin n → ι, (∏ j, u (w j)) • p (fun j => e (w j)) := by
  classical
  rw [p.map_sum (fun _ i => u i • e i)]
  exact Finset.sum_congr rfl fun w _ => p.map_smul_univ (fun j => u (w j)) (fun j => e (w j))

/-- Taylor coefficients evaluated on a fixed list of coordinate vectors
have a geometric bound as long as the original series has positive radius. -/
theorem exists_norm_coordinateTaylorCoeff_le (p : FormalMultilinearSeries ℝ P F) (e : ι → P)
    {r : ℝ≥0} (hr : 0 < r) (hpr : (r : ℝ≥0∞) < p.radius) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
      ∀ n : ℕ, ∀ w : Fin n → ι, ‖p n (fun j => e (w j))‖ ≤ C * L ^ n := by
  obtain ⟨C,hC,hp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr hpr
  let K := 1 + ∑ i, ‖e i‖
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C,K / (r : ℝ),hC,div_pos hK hr,?_⟩
  intro n w
  have hle (i : ι) : ‖e i‖ ≤ K :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (e j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hProd : (∏ j, ‖e (w j)‖) ≤ K ^ n := by
    calc
      _ ≤ ∏ _j : Fin n, K := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hle (w j))
      _ = _ := by simp
  calc
    _ ≤ ‖p n‖ * ∏ j, ‖e (w j)‖ := (p n).le_opNorm _
    _ ≤ (C / (r : ℝ) ^ n) * K ^ n := mul_le_mul (hp n) hProd (by positivity) (by positivity)
    _ = _ := by simp only [div_pow, div_eq_mul_inv]; ring

/-- A finite family of Sobolev coordinate fields reconstructs a uniformly
small real pointwise jet when its product Sobolev norm is small. -/
theorem exists_norm_chartBesselJet_le (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (e : ι → P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ι → H^{s}(E)) (x : E),
      ‖∑ i, (chartBesselPointEvalL hs h₀ x (u i)).re • e i‖ ≤ K * ‖u‖ := by
  obtain ⟨C,hC,hE⟩ := exists_norm_chartBesselPointEvalL_le hs h₀
  refine ⟨C * ∑ i, ‖e i‖, mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro u x
  calc
    _ ≤ ∑ i, (C * ‖u‖) * ‖e i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (Complex.abs_re_le_norm _).trans
        (((chartBesselPointEvalL hs h₀ x).le_opNorm (u i)).trans
          (mul_le_mul (hE x) (norm_le_pi_norm u i) (norm_nonneg _) hC))
    _ = _ := by rw [← Finset.mul_sum]; ring

end

end Schauder.Analyticity
