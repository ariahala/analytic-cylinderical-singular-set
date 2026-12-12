import Schauder.PDE.Radial.Cutoff.RadialLogCutoff
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffDerivatives
import Schauder.PDE.Radial.Coordinates.RadialAnnulusInverseSquare

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem laplacian_contDiff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  first
  | exact hf.deriv' (by norm_num)
  | exact hf.deriv (by norm_num)
  | exact hf.deriv'
  | exact hf.deriv

private theorem laplacian_continuous_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  have hd : ContDiff ℝ 0 (deriv f) := by
    first
    | exact hf.deriv' (by norm_num)
    | exact hf.deriv (by norm_num)
    | exact hf.deriv'
    | exact hf.deriv
  exact hd.continuous

private theorem laplacian_deriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hfg : g =ᶠ[𝓝 r] f) :
    deriv g r = deriv f r := by
  have hg : HasDerivAt g (deriv f r) r := by
    first
    | exact hf.hasDerivAt.congr_of_eventuallyEq hfg
    | exact hf.hasDerivAt.congr_of_eventuallyEq hfg.symm
  exact hg.deriv

private theorem laplacian_deriv_zero_on_closure {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : Continuous (deriv f)) {c : ℝ}
    (hc : ∀ r ∈ s, f r = c) :
    ∀ r ∈ closure s, deriv f r = 0 := by
  have hclosed : IsClosed {r : ℝ | deriv f r = 0} :=
    isClosed_eq hf continuous_const
  apply closure_minimal _ hclosed
  intro r hr
  have heq : f =ᶠ[𝓝 r] (fun _ : ℝ => c) := by
    filter_upwards [hs.mem_nhds hr] with t ht
    exact hc t ht
  have hd : HasDerivAt f 0 r := by
    first
    | exact (hasDerivAt_const r c).congr_of_eventuallyEq heq
    | exact (hasDerivAt_const r c).congr_of_eventuallyEq heq.symm
  exact hd.deriv

/-- The radial Laplacian of the logarithmic cutoff has unit-ball `L¹` norm at most
`C / L`. In dimension two only the second derivative of the fixed profile contributes. -/
theorem integrableOn_radialLogCutoff_laplacian_and_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let E : Vec k → ℝ := fun x =>
        if x = 0 then 0 else
          deriv (deriv (radialLogCutoff L)) ‖x‖ +
            ((k : ℝ) - 1) / ‖x‖ * deriv (radialLogCutoff L) ‖x‖
      IntegrableOn E (Metric.ball 0 1) ∧
        (∫ x in Metric.ball 0 1, |E x|) ≤ C / L := by
  let χ : ℝ → ℝ := Real.smoothTransition
  have hχ : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff
  have hχ' := laplacian_contDiff_deriv hχ
  have hχ'' := laplacian_continuous_deriv hχ'
  have hcont : Continuous (fun q : ℝ => |deriv χ q| + |deriv (deriv χ) q|) :=
    hχ'.continuous.abs.add hχ''.abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcont).bddAbove
  have hMbound (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      |deriv χ q| + |deriv (deriv χ) q| ≤ M :=
    hM ⟨q, hq, rfl⟩
  have hM₀ : 0 ≤ M :=
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hMbound 0 ⟨le_rfl, zero_le_one⟩)
  let d : ℝ := (k : ℝ) - 2
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hk)
  let D : ℝ := d * M + M
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hd hM₀) hM₀
  let W : ℝ := (k : ℝ) * (volume : Measure (Vec k)).real (Metric.ball 0 1)
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
  refine ⟨W * D, mul_nonneg hW hD, ?_⟩
  intro L hL E
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let a : ℝ := Real.exp (-2 * L)
  let b : ℝ := Real.exp (-L)
  have ha : 0 < a := Real.exp_pos _
  have hbpos : 0 < b := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith only [hLp])
  have hb : b ≤ 1 := by
    change Real.exp (-L) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hLp.le)
  let A : ℝ := if k = 2 then M / L ^ 2 else D / L
  have hA : 0 ≤ A := by
    dsimp only [A]
    split
    · exact div_nonneg hM₀ (sq_nonneg L)
    · exact div_nonneg hD hLp.le
  let F : Vec k → ℝ := fun x => (Ioo a b).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖
  have hF₀ (x : Vec k) : 0 ≤ F x := by
    by_cases hx : ‖x‖ ∈ Ioo a b
    · simpa only [F, indicator_of_mem hx] using inv_nonneg.mpr (sq_nonneg ‖x‖)
    · simp [F, hx]
  obtain ⟨hF, htwo, hhigh⟩ := integral_radial_annulus_inv_sq k hk a b ha hab hb
  change Integrable F at hF
  change k = 2 → (∫ x, F x) = W * Real.log (b / a) at htwo
  change 2 < k → (∫ x, F x) ≤ W at hhigh

  let f : ℝ → ℝ := radialLogCutoff L
  obtain ⟨hfSmooth, hfzero, hfone, _⟩ := radialLogCutoff_properties L hLp
  have hf : ContDiff ℝ 2 f := hfSmooth.of_le (by simp)
  have hf' := laplacian_contDiff_deriv hf
  have hf'' := laplacian_continuous_deriv hf'
  have hleft' := laplacian_deriv_zero_on_closure isOpen_Iio hf'.continuous
    (fun r (hr : r ∈ Iio a) => hfzero r (show r < a from hr).le)
  have hright' := laplacian_deriv_zero_on_closure isOpen_Ioi hf'.continuous
    (fun r (hr : r ∈ Ioi b) => hfone r (show b < r from hr).le)
  have hleft'' := laplacian_deriv_zero_on_closure isOpen_Iio hf''
    (fun r (hr : r ∈ Iio a) => hleft' r (subset_closure hr))
  have hright'' := laplacian_deriv_zero_on_closure isOpen_Ioi hf''
    (fun r (hr : r ∈ Ioi b) => hright' r (subset_closure hr))

  let η : ℝ → ℝ := fun s => χ (2 + Real.log s / L)
  let q : ℝ → ℝ := fun r => 2 + Real.log r / L
  have hη (r : ℝ) (hr : 0 < r) : η =ᶠ[𝓝 r] f := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (if_pos (show 0 < s from hs)).symm
  have hη' (r : ℝ) (hr : 0 < r) : deriv η r = deriv f r :=
    laplacian_deriv_eq_of_eventuallyEq (hf.differentiable (by norm_num) r) (hη r hr)
  have hformula (r : ℝ) (hr : 0 < r) :
      deriv (deriv f) r + ((k : ℝ) - 1) / r * deriv f r =
        (d * deriv χ (q r) / L + deriv (deriv χ) (q r) / L ^ 2) / r ^ 2 := by
    have heq : deriv η =ᶠ[𝓝 r] deriv f := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hη' s hs
    have hη'' : deriv (deriv η) r = deriv (deriv f) r :=
      laplacian_deriv_eq_of_eventuallyEq (hf'.differentiable (by norm_num) r) heq
    rw [← hη' r hr, ← hη'']
    exact (radialLogCutoff_translation_derivatives k χ hχ L r hLp hr).2

  have hnum (r : ℝ) (hr : r ∈ Ioo a b) :
      |d * deriv χ (q r) / L + deriv (deriv χ) (q r) / L ^ 2| ≤ A := by
    have hrpos : 0 < r := ha.trans hr.1
    have hlo : -2 * L ≤ Real.log r := (Real.le_log_iff_exp_le hrpos).2 hr.1.le
    have hhi : Real.log r ≤ -L := (Real.log_le_iff_le_exp hrpos).2 hr.2.le
    have hlo' : -2 ≤ Real.log r / L := (le_div_iff₀ hLp).2 hlo
    have hhi' : Real.log r / L ≤ -1 :=
      (div_le_iff₀ hLp).2 (by simpa only [neg_one_mul] using hhi)
    have hq : q r ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ 2 + Real.log r / L ∧ 2 + Real.log r / L ≤ 1
      constructor <;> linarith only [hlo', hhi']
    have h₁ : |deriv χ (q r)| ≤ M :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hMbound _ hq)
    have h₂ : |deriv (deriv χ) (q r)| ≤ M :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hMbound _ hq)
    by_cases hk₂ : k = 2
    · have hd₀ : d = 0 := by simp [d, hk₂]
      simp only [hd₀, zero_mul, zero_div, zero_add, A, if_pos hk₂,
        abs_div, abs_of_nonneg (sq_nonneg L)]
      exact div_le_div_of_nonneg_right h₂ (sq_nonneg L)
    · have hLL : L ≤ L ^ 2 := by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL hLp.le
      have habs₁ :
          |d * deriv χ (q r) / L| = d * |deriv χ (q r)| / L := by
        rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hLp]
      have habs₂ :
          |deriv (deriv χ) (q r) / L ^ 2| = |deriv (deriv χ) (q r)| / L ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg L)]
      calc
        |d * deriv χ (q r) / L + deriv (deriv χ) (q r) / L ^ 2| ≤
            |d * deriv χ (q r) / L| + |deriv (deriv χ) (q r) / L ^ 2| :=
          abs_add_le _ _
        _ = d * |deriv χ (q r)| / L + |deriv (deriv χ) (q r)| / L ^ 2 := by
          rw [habs₁, habs₂]
        _ ≤ d * M / L + M / L ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hd) hLp.le)
            (div_le_div_of_nonneg_right h₂ (sq_nonneg L))
        _ ≤ A := by
          have hA₃ : A = (d * M + M) / L := if_neg hk₂
          rw [hA₃, add_div]
          exact add_le_add le_rfl (div_le_div_of_nonneg_left hM₀ hLp hLL)

  have hmajor (x : Vec k) : |E x| ≤ A * F x := by
    by_cases hx : x = 0
    · rw [show E x = 0 by simp [E, hx], abs_zero]
      exact mul_nonneg hA (hF₀ x)
    · let r : ℝ := ‖x‖
      have hr : 0 < r := norm_pos_iff.mpr hx
      have hE : E x = deriv (deriv f) r + ((k : ℝ) - 1) / r * deriv f r := if_neg hx
      by_cases hann : r ∈ Ioo a b
      · have hFx : F x = (r ^ 2)⁻¹ := indicator_of_mem hann _
        rw [hE, hformula r hr, hFx, abs_div, abs_of_nonneg (sq_nonneg r),
          ← div_eq_mul_inv A (r ^ 2)]
        exact div_le_div_of_nonneg_right (hnum r hann) (sq_nonneg r)
      · have hvan : deriv f r = 0 ∧ deriv (deriv f) r = 0 := by
          by_cases hra : r ≤ a
          · have hm : r ∈ closure (Iio a) := by
              simpa only [closure_Iio, mem_Iic] using hra
            exact ⟨hleft' r hm, hleft'' r hm⟩
          · have hbr : b ≤ r := le_of_not_gt fun hrb => hann ⟨lt_of_not_ge hra, hrb⟩
            have hm : r ∈ closure (Ioi b) := by
              simpa only [closure_Ioi, mem_Ici] using hbr
            exact ⟨hright' r hm, hright'' r hm⟩
        rw [hE, hvan.1, hvan.2, mul_zero, add_zero, abs_zero]
        exact mul_nonneg hA (hF₀ x)

  have hmeas : Measurable E := by
    have hsingleton : MeasurableSet {x : Vec k | x = 0} := measurableSet_singleton 0
    have hcomb : Measurable (fun x : Vec k =>
        deriv (deriv f) ‖x‖ + ((k : ℝ) - 1) / ‖x‖ * deriv f ‖x‖) :=
      (hf''.measurable.comp continuous_norm.measurable).add
        ((measurable_const.div continuous_norm.measurable).mul
          (hf'.continuous.measurable.comp continuous_norm.measurable))
    exact Measurable.ite hsingleton measurable_const hcomb
  have hAF : Integrable (fun x : Vec k => A * F x) := hF.const_mul A
  have hE : Integrable E := hAF.mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hmajor x)
  have hEabs : Integrable (fun x => |E x|) := by
    simpa only [Real.norm_eq_abs] using hE.norm
  refine ⟨hE.integrableOn, ?_⟩
  have hsupp : (Metric.ball (0 : Vec k) 1).indicator (fun x => A * F x) =
      (fun x => A * F x) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Vec k) 1
    · simp only [indicator_of_mem hx]
    · have hnot : ‖x‖ ∉ Ioo a b := by
        intro hann
        apply hx
        rw [Metric.mem_ball, dist_zero_right]
        exact hann.2.trans_le hb
      simp [hx, F, hnot]
  calc
    (∫ x in Metric.ball 0 1, |E x|) ≤ ∫ x in Metric.ball 0 1, A * F x :=
      integral_mono_ae hEabs.integrableOn hAF.integrableOn (Eventually.of_forall hmajor)
    _ = A * (∫ x, F x) := by
      rw [← integral_indicator measurableSet_ball, hsupp, integral_const_mul]
    _ ≤ W * D / L := by
      by_cases hk₂ : k = 2
      · have hlog : Real.log (b / a) = L := by
          rw [Real.log_div hbpos.ne' ha.ne', show Real.log b = -L from Real.log_exp _,
            show Real.log a = -2 * L from Real.log_exp _]
          ring
        have hD₂ : D = M := by simp [D, d, hk₂]
        have hA₂ : A = M / L ^ 2 := if_pos hk₂
        rw [htwo hk₂, hlog, hA₂, hD₂]
        apply le_of_eq
        field_simp [hLp.ne'] <;> ring
      · have hk₃ : 2 < k := lt_of_le_of_ne hk (Ne.symm hk₂)
        have hA₃ : A = D / L := if_neg hk₂
        rw [hA₃]
        calc
          D / L * (∫ x, F x) ≤ D / L * W :=
            mul_le_mul_of_nonneg_left (hhigh hk₃) (div_nonneg hD hLp.le)
          _ = W * D / L := by ring

end Schauder
