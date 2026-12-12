import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.Sobolev.BesselPotential.PowerSeries

/-! # The square-root increment in the scalar Sobolev algebra -/

namespace Schauder.Analyticity

open Filter MeasureTheory Module TemperedDistribution
open scoped BesselPotentialSpace Distributions ENNReal SchwartzMap Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private theorem norm_choose_half_le_one (n : ℕ) : ‖Ring.choose (1 / 2 : ℂ) n‖ ≤ 1 := by
  have hP (k : ℕ) : ‖(descPochhammer ℤ k).smeval (1 / 2 : ℂ)‖ ≤ (k.factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, norm_mul,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      have hk : ‖(1 / 2 : ℂ) - (k : ℂ)‖ ≤ (k : ℝ) + 1 :=
        (norm_sub_le _ _).trans (by
          norm_num [norm_div]
          linarith)
      exact (mul_le_mul ih hk (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  rw [Ring.choose_eq_smul, norm_smul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hP n) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n))

private theorem hasSum_halfPowerSubOne {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.choose (1 / 2 : ℂ) (n + 1) * z ^ (n + 1))
      ((1 + z) ^ (1 / 2 : ℂ) - 1) := by
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hz
  have H := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hz'
  rw [zero_add] at H
  have H' : HasSum (fun n : ℕ => Ring.choose (1 / 2 : ℂ) n * z ^ n)
      ((1 + z) ^ (1 / 2 : ℂ)) := by
    simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using H
  simpa using (hasSum_nat_add_iff' 1).2 H'

/-- On a sufficiently small ball of scalar (H^s), the principal half-power
of `1+u`, minus its constant term, has norm bound `2*‖u‖` and Lipschitz bound
with constant `4`. The same ball gives the almost-everywhere bound `‖u‖ ≤ 1/2`. -/
theorem exists_sobolev_halfPowerSubOne_bounds {s : ℝ} (hs : finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {u : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))),
        C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 → ∀ᵐ x ∂volume, ‖u x‖ ≤ 1 / 2) ∧
      (∀ {u : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))),
        C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 →
        ∃ v : Lp ℂ 2 (volume : Measure E),
          v =ᵐ[volume] (fun x => (1 + u x) ^ (1 / 2 : ℂ) - 1) ∧
          ∃ hv : MemSobolev s 2 (v : 𝓢'(E, ℂ)),
            ‖hv.toBesselPotentialSpace‖ ≤ 2 * ‖hu.toBesselPotentialSpace‖) ∧
      (∀ {u w : Lp ℂ 2 (volume : Measure E)}
        (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) (hw : MemSobolev s 2 (w : 𝓢'(E, ℂ))),
        C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 → C * ‖hw.toBesselPotentialSpace‖ ≤ 1 / 2 →
        ∀ {v z : Lp ℂ 2 (volume : Measure E)}
          (hv : MemSobolev s 2 (v : 𝓢'(E, ℂ))) (hz : MemSobolev s 2 (z : 𝓢'(E, ℂ))),
          v =ᵐ[volume] (fun x => (1 + u x) ^ (1 / 2 : ℂ) - 1) →
          z =ᵐ[volume] (fun x => (1 + w x) ^ (1 / 2 : ℂ) - 1) →
          ‖hv.toBesselPotentialSpace - hz.toBesselPotentialSpace‖ ≤
            4 * ‖hu.toBesselPotentialSpace - hw.toBesselPotentialSpace‖) := by
  obtain ⟨Cp, hCp, hp⟩ := TemperedDistribution.exists_hasSum_mul_pow (E := E) hs
  obtain ⟨Cl, hCl, hl⟩ := TemperedDistribution.exists_norm_toBesselPotentialSpace_sub_le_of_hasSum_mul_pow
    (E := E) hs
  obtain ⟨Cs, _, hsup⟩ := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := ℂ) hs
  let C := max 1 (max Cp (max Cl Cs))
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hpC : Cp ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hlC : Cl ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsC : Cs ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsmall {u : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ)))
      (huC : C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2) : ∀ᵐ x ∂volume, ‖u x‖ ≤ 1 / 2 := by
    filter_upwards [hsup hu] with x hx
    exact hx.trans ((mul_le_mul_of_nonneg_right hsC (norm_nonneg _)).trans huC)
  let a (n : ℕ) := Ring.choose (1 / 2 : ℂ) (n + 1)
  have hpow {r : ℝ} (hr : 0 ≤ r) (hr₂ : r ≤ 1 / 2) (n : ℕ) :
      ‖a n‖ * r ^ n ≤ (1 / 2 : ℝ) ^ n :=
    (mul_le_of_le_one_left (pow_nonneg hr n) (norm_choose_half_le_one _)).trans
      (pow_le_pow_left₀ hr hr₂ n)
  have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hgeom' : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) 4 := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
      (r := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1
    · funext n
      simp
    · norm_num
  refine ⟨C,hC,hsmall,?_,?_⟩
  · intro u hu huC
    have hx₀ : 0 ≤ Cp * ‖hu.toBesselPotentialSpace‖ := mul_nonneg hCp (norm_nonneg _)
    have hx₂ : Cp * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hpC (norm_nonneg _)).trans huC
    have hbound := hpow hx₀ hx₂
    have hsum := hgeom.summable.of_nonneg_of_le (fun n => by positivity) hbound
    obtain ⟨v,hv,hvs,hnorm⟩ := hp hu hsum
    refine ⟨v,?_,hvs,?_⟩
    · filter_upwards [hv,hsmall hu huC] with x hvx hx
      exact hvx.unique (hasSum_halfPowerSubOne (hx.trans_lt (by norm_num)))
    · have hmajorant := Summable.tsum_le_tsum hbound hsum hgeom.summable
      rw [hgeom.tsum_eq] at hmajorant
      rw [mul_comm (2 : ℝ)]
      exact hnorm.trans (mul_le_mul_of_nonneg_left hmajorant (norm_nonneg _))
  · intro u w hu hw huC hwC v z hv hz hvu hzw
    let R := max ‖hu.toBesselPotentialSpace‖ ‖hw.toBesselPotentialSpace‖
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
    have hCR : C * R ≤ 1 / 2 := by
      dsimp only [R]
      rw [mul_max_of_nonneg _ _ hC.le]
      exact max_le huC hwC
    have hx₀ : 0 ≤ Cl * R := mul_nonneg hCl hR
    have hx₂ : Cl * R ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hlC hR).trans hCR
    have hbound (n : ℕ) : ‖a n‖ * (n + 1) * (Cl * R) ^ n ≤
        ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
      rw [mul_comm (‖a n‖) ((n : ℝ) + 1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow hx₀ hx₂ n) (by positivity)
    have hsum := hgeom'.summable.of_nonneg_of_le (fun n => by positivity) hbound
    have h := hl hu hw (R := R) (le_max_left _ _) (le_max_right _ _) hsum hv hz
      (by filter_upwards [hvu,hsmall hu huC] with x he hx
          rw [he]; exact hasSum_halfPowerSubOne (hx.trans_lt (by norm_num)))
      (by filter_upwards [hzw,hsmall hw hwC] with x he hx
          rw [he]; exact hasSum_halfPowerSubOne (hx.trans_lt (by norm_num)))
    have hmajorant := Summable.tsum_le_tsum hbound hsum hgeom'.summable
    rw [hgeom'.tsum_eq] at hmajorant
    exact h.trans (mul_le_mul_of_nonneg_right hmajorant (norm_nonneg _))

/-- The principal half-power representative of a real perturbation on this
ball comes from the real square root. -/
theorem exists_mem_realSobolevFunctions_sqrtSubOne {s : ℝ} (hs : finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ} {u : Lp ℂ 2 (volume : Measure E)}
      (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))),
      u =ᵐ[volume] (fun x => (f x : ℂ)) → C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 →
      (fun x => Real.sqrt (1 + f x) - 1) ∈ realSobolevFunctions E s 2 := by
  obtain ⟨C,hC,hsmall,hex,_⟩ := exists_sobolev_halfPowerSubOne_bounds (E := E) hs
  refine ⟨C,hC,?_⟩
  intro f u hu huf huC
  obtain ⟨v,hv,hvs,_⟩ := hex hu huC
  apply mem_realSobolevFunctions_of_ae_eq_ofReal hvs
  filter_upwards [hv,huf,hsmall hu huC] with x hx hux hhalf
  have habs : |f x| ≤ 1 / 2 := by simpa only [hux, Complex.norm_real, Real.norm_eq_abs] using hhalf
  have hnonneg : 0 ≤ 1 + f x := by linarith [(abs_le.mp habs).1]
  rw [hx,hux,Complex.ofReal_sub,Complex.ofReal_one,Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hnonneg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]

end Schauder.Analyticity
