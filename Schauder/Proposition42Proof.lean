import Schauder.Estimates.Translation.Trace.TranslationTraceCorrectionBounds
import Schauder.Estimates.Translation.TranslationWeightedHessianEstimate
import Schauder.Estimates.Translation.TranslationEstimateTraces
import Schauder.Estimates.Translation.TranslationJetLinearity
import Schauder.Analysis.Holder.CylinderHolderAlgebra

namespace Schauder

open Set
open scoped NNReal ENNReal

private theorem cylHolder_congr_on {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) {u v : Point n → E} (h : EqOn u v (cylinder n R)) :
    cylHolder α R u = cylHolder α R v := by
  have he (p : cylinder n R) : u p.val = v p.val := h p.property
  simp only [cylHolder, cylSup, he]

/-- Proposition 4.2 of the manuscript, the translation-mode Schauder
estimate including its three spine conclusions. -/
theorem proposition_4_2_proved : proposition_4_2 := by
  intro k n hk hn α hα hα₁
  obtain ⟨Ca, D, hCorrection⟩ := exists_translation_trace_correction_bounds k n hk α hα hα₁
  obtain ⟨Cv, hRemainder⟩ :=
    exists_translation_remainder_weighted_hessian_estimate k n hk hn α hα hα₁
  let C := Ca + Cv * (1 + D)
  refine ⟨C, ?_⟩
  intro m hm z f hz hzSup hf hEq _hweak R B
  obtain ⟨a, ha, haSup, haEst, hgEst, hgDecay, hgSpine⟩ := hCorrection hf
  let v := z - a
  let g (p : Point n) := f p - p.1 • translationOp k a p
  let Z := (cylSup 1 z).toNNReal
  let F := (cylHolder α 1 f).toNNReal
  let M := Z + F
  let K := D * F
  have hZ : (Z : ℝ≥0∞) = cylSup 1 z := ENNReal.coe_toNNReal hzSup.ne
  have hF : (F : ℝ≥0∞) = cylHolder α 1 f := ENNReal.coe_toNNReal hf.ne
  have hv : ContDiffOn ℝ 2 v (cylinder n 1) := hz.sub ha
  have hOpen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hM (p : Point n) (hp : p ∈ cylinder n 1) : ‖v p‖ ≤ (M : ℝ) := by
    have hza : ‖z p‖ ≤ (Z : ℝ) := norm_le_toReal_cylSup hzSup hp
    have hb : ‖a p‖ ≤ (F : ℝ) :=
      (norm_le_toReal_cylSup (haSup.trans_lt hf) hp).trans (ENNReal.toReal_mono hf.ne haSup)
    change ‖z p - a p‖ ≤ (M : ℝ)
    simpa only [M, NNReal.coe_add] using (norm_sub_le (z p) (a p)).trans (add_le_add hza hb)
  have hvEq (p : Point n) (hp : p ∈ cylinder n 1) :
      translationOp k v p = p.1⁻¹ • g p := by
    have hzAt := hz.contDiffAt (hOpen.mem_nhds hp)
    have haAt := ha.contDiffAt (hOpen.mem_nhds hp)
    change translationOp k (z - a) p = _
    rw [translationOp_sub k z a hzAt haAt, hEq p hp]
    simp only [g, smul_sub, smul_smul, inv_mul_cancel₀ hp.1.1.ne', one_smul]
  have hgK : cylHolder α 1 g ≤ (K : ℝ≥0∞) := by
    simpa only [K, ENNReal.coe_mul, hF] using hgEst
  have hDecay (p : Point n) (hp : p ∈ cylinder n 1) : ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
    simpa only [K, F, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal] using hgDecay p hp
  have hvEst := hRemainder m hm M K v g hv hM hvEq hgK (fun y _ => hgSpine y) hDecay
  have hR : R ≤ 1 := by norm_num [R]
  have hsub : cylinder n R ⊆ cylinder n 1 :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  have hJet (p : Point n) (hp : p ∈ cylinder n R) :=
    cylinder_jets_sub z a (hz.contDiffAt (hOpen.mem_nhds (hsub hp)))
      (ha.contDiffAt (hOpen.mem_nhds (hsub hp)))
  have hG : EqOn (cylGradient z) (cylGradient v + cylGradient a) (cylinder n R) := by
    intro p hp
    change cylGradient z p = cylGradient v p + cylGradient a p
    rw [show cylGradient v p = cylGradient z p - cylGradient a p from (hJet p hp).1, sub_add_cancel]
  have hH : EqOn (weightedHessian z) (weightedHessian v + weightedHessian a) (cylinder n R) := by
    intro p hp
    change weightedHessian z p = weightedHessian v p + weightedHessian a p
    rw [show weightedHessian v p = weightedHessian z p - weightedHessian a p from (hJet p hp).2,
      sub_add_cancel]
  have hA : cylHolder α R (cylGradient a) + cylHolder α R (weightedHessian a) ≤
      (Ca : ℝ≥0∞) * cylHolder α 1 f :=
    (add_le_add (cylHolder_mono_radius α hR _) (cylHolder_mono_radius α hR _)).trans haEst
  have hData : (M + K : ℝ≥0) ≤ (1 + D) * (F + Z) := by
    calc
      _ = F + Z + D * F := by unfold M K; ac_rfl
      _ ≤ F + Z + D * (F + Z) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ Z)) (by positivity))
      _ = _ := by ring
  have hBnd : ((Cv * (M + K) : ℝ≥0) : ℝ≥0∞) + (Ca : ℝ≥0∞) * cylHolder α 1 f ≤
      (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
    rw [← hF, ← hZ]
    push_cast
    exact_mod_cast (calc
      Cv * (M + K) + Ca * F ≤ Cv * ((1 + D) * (F + Z)) + Ca * (F + Z) :=
        add_le_add (mul_le_mul_of_nonneg_left hData (by positivity))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ Z)) (by positivity))
      _ = C * (F + Z) := by unfold C; ring)
  have hEst : cylHolder α R (cylGradient z) + cylHolder α R (weightedHessian z) ≤
      (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
    rw [cylHolder_congr_on α R hG, cylHolder_congr_on α R hH]
    calc
      _ ≤ (cylHolder α R (cylGradient v) + cylHolder α R (cylGradient a)) +
          (cylHolder α R (weightedHessian v) + cylHolder α R (weightedHessian a)) :=
        add_le_add (cylHolder_add_le α R _ _) (cylHolder_add_le α R _ _)
      _ = (cylHolder α R (cylGradient v) + cylHolder α R (weightedHessian v)) +
          (cylHolder α R (cylGradient a) + cylHolder α R (weightedHessian a)) := by ac_rfl
      _ ≤ _ := (add_le_add hvEst hA).trans hBnd
  have hFinite : cylHolder α R (cylGradient z) + cylHolder α R (weightedHessian z) < ⊤ :=
    hEst.trans_lt (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hf, hzSup⟩))
  obtain ⟨hgrad, hhess⟩ := ENNReal.add_lt_top.mp hFinite
  exact ⟨hEst, translation_estimate_trace_conclusions hk hα hα₁ hz hf hEq hgrad hhess⟩

end Schauder
