import Schauder.Estimates.Translation.Trace.TraceScaleDerivatives

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem scaledTraceProfile_smooth_uniform_support
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n))) ∧
    ∀ r x, r ∈ Set.Ioo (0 : ℝ) 1 → x ∉ Metric.closedBall (0 : Vec n) R →
      scaledTraceProfile j ψ r x = 0 := by
  constructor
  · let S := Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n))
    have hfst : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => q.1) S :=
      contDiff_fst.contDiffOn
    have hsnd : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => q.2) S :=
      contDiff_snd.contDiffOn
    have hinv : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => q.1⁻¹) S :=
      hfst.inv (by
        intro q hq
        exact (ne_of_gt hq.1.1))
    have hpow : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => q.1 ^ (n + j)) S :=
      hfst.pow (n + j)
    have hweight : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => (q.1 ^ (n + j))⁻¹) S :=
      hpow.inv (by
        intro q hq
        exact pow_ne_zero _ (ne_of_gt hq.1.1))
    have harg : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => q.1⁻¹ • q.2) S :=
      hinv.smul hsnd
    have hprofile : ContDiffOn ℝ (↑(⊤ : ENat))
        (fun q : ℝ × Vec n => ψ (q.1⁻¹ • q.2)) S :=
      hψ.contDiffOn.comp harg (by
        intro q hq
        exact Set.mem_univ _)
    simpa only [scaledTraceProfile] using hweight.mul hprofile
  · intro r x hr hxout
    have hrpos : 0 < r := hr.1
    have harg : r⁻¹ • x ∉ tsupport ψ := by
      intro h
      have hball := hsupp h
      have hnormarg : ‖r⁻¹ • x‖ ≤ R := by
        simpa [Metric.mem_closedBall] using hball
      have hnormscale : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
      have hnormx : ‖x‖ = r * ‖r⁻¹ • x‖ := by
        rw [hnormscale]
        calc
          ‖x‖ = (r * r⁻¹) * ‖x‖ := by
            rw [mul_inv_cancel₀ (ne_of_gt hrpos), one_mul]
          _ = r * (r⁻¹ * ‖x‖) := by ring
      have hxbound : ‖x‖ ≤ R := by
        calc
          ‖x‖ = r * ‖r⁻¹ • x‖ := hnormx
          _ ≤ r * R := mul_le_mul_of_nonneg_left hnormarg hrpos.le
          _ ≤ R := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) hR]
      have hxnotle : ¬ ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall] using hxout
      exact hxnotle hxbound
    have hzero : ψ (r⁻¹ • x) = 0 := by
      by_contra hne
      apply harg
      change r⁻¹ • x ∈ closure (Function.support ψ)
      exact subset_closure (by
        simpa [Function.mem_support] using hne)
    simp [scaledTraceProfile, hzero]

end Schauder
