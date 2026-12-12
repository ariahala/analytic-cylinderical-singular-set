import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Estimates.Translation.DimensionOne.EvenLiftGradient
import Schauder.Estimates.Translation.DimensionOne.RadialSpineTrace
import Schauder.Estimates.Translation.Trace.TranslationTangentialSpineTrace
import Schauder.Estimates.Translation.DimensionOne.EvenLiftWeightedHessian
import Schauder.Estimates.Translation.TranslationWeightedHessianSpine
import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization

namespace Schauder

open scoped ENNReal NNReal

open private norm_sub_spine_le from Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization

/-- Remark 8.2, including the joint estimates and the three spine traces in
effective radial dimension one. -/
theorem remark_8_2_proved : remark_8_2 := by
  intro n hn α hα hα₁
  obtain ⟨Cg, Dg, hGrad⟩ := exists_translation_one_lifted_gradient n hn α hα hα₁
  obtain ⟨Ch, hHess⟩ :=
    exists_translation_weighted_hessian_of_lifted_gradient 1 n (by norm_num) α hα hα₁
  refine ⟨Ch * (1 + Cg * (1 + 2 * Dg)), ?_⟩
  intro m _ z f hz hzSup hf _ hw hsp R B
  let M : ℝ≥0 := (cylSup 1 z).toNNReal
  let K : ℝ≥0 := (cylHolder α 1 f).toNNReal
  let A := Cg * (M + Dg * K + Dg * K)
  have hMcast : (M : ℝ≥0∞) = cylSup 1 z := ENNReal.coe_toNNReal hzSup.ne
  have hKcast : (K : ℝ≥0∞) = cylHolder α 1 f := ENNReal.coe_toNNReal hf.ne
  have hM (p : Point n) (hp : p ∈ cylinder n 1) : ‖z p‖ ≤ (M : ℝ) := by
    simpa only [M, ENNReal.coe_toNNReal_eq_toReal] using norm_le_toReal_cylSup hzSup hp
  have hdec (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
    simpa only [K, ENNReal.coe_toNNReal_eq_toReal, sub_zero] using
      norm_sub_spine_le hα hα₁ hf hp (hsp p.2 hp.2)
  obtain ⟨hP, hF, V, hVu, hEqV, hV, hVM, hVA, hVα⟩ :=
    hGrad (1 + m) M K z f hz hM hw hKcast.ge hdec
  have hEst := hHess (1 + m) M K A z f hz hKcast.ge hdec hP hF V hVu hEqV hV hVM hVA hVα
  have hA : A ≤ Cg * (1 + 2 * Dg) * (M + K) := by
    have h1 : M ≤ M + K := le_add_of_nonneg_right zero_le
    have h2 : K ≤ M + K := le_add_of_nonneg_left zero_le
    calc
      A ≤ Cg * ((M + K) + Dg * (M + K) + Dg * (M + K)) := by
        unfold A
        gcongr
      _ = _ := by ring
  have hC : Ch * (M + K + A) ≤ Ch * (1 + Cg * (1 + 2 * Dg)) * (M + K) := by
    calc
      _ ≤ Ch * (M + K + Cg * (1 + 2 * Dg) * (M + K)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) zero_le
      _ = _ := by ring
  have hFinal : cylHolder α R (cylGradient z) + cylHolder α R (weightedHessian z) ≤
      (↑(Ch * (1 + Cg * (1 + 2 * Dg))) : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
    have h := hEst.trans (ENNReal.coe_le_coe.mpr hC)
    simpa only [ENNReal.coe_mul, ENNReal.coe_add, hMcast, hKcast, add_comm (cylSup 1 z)]
      using h
  have hFin := hFinal.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨hf, hzSup⟩))
  obtain ⟨hgrad, hhess⟩ := ENNReal.add_lt_top.mp hFin
  refine ⟨hFinal, translation_spine_trace_c1_holder_of_gradient hα hα₁ hz hgrad, ?_, ?_⟩
  · intro y hy
    exact translation_one_radial_trace_zero_of_even_lift z V hV hEqV hy
  · have hR : R ≤ 1 := by norm_num [R]
    have hsub : cylinder n R ⊆ cylinder n 1 :=
      Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
    exact weightedHessian_spine_zero_of_cylHolder hα (by norm_num [R]) (hz.mono hsub) hgrad hhess

end Schauder
