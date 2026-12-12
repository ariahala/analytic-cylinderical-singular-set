import Schauder.Estimates.Translation.Trace.TranslationTangentialSpineTrace
import Schauder.Estimates.Translation.TranslationWeightedHessianSpine
import Schauder.Estimates.Translation.Trace.TranslationRadialTrace

namespace Schauder

open scoped ENNReal NNReal

/-- The three translation spine conclusions follow from the quantitative
gradient and weighted Hessian estimate and the classical equation. -/
theorem translation_estimate_trace_conclusions {k n m : ℕ} (hk : 2 ≤ k)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) {z f : Point n → Vec (k + m)}
    (hz : ContDiffOn ℝ 2 z (cylinder n 1))
    (hf : cylHolder α 1 f < ⊤)
    (hEq : ∀ p ∈ cylinder n 1, translationOp k z p = p.1⁻¹ • f p)
    (hgrad : cylHolder α (1 / 2) (cylGradient z) < ⊤)
    (hhess : cylHolder α (1 / 2) (weightedHessian z) < ⊤) :
    let R : ℝ := 1 / 2
    let B : Set (Vec n) := Metric.ball 0 R
    (∃ t : Vec n → Vec (k + m),
      (∀ y ∈ B, has_spine_value R z y (t y)) ∧ ContDiffOn ℝ 1 t B ∧
      ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ t) B) ∧
    (∀ y ∈ B, ∃ b : Vec (k + m),
      has_spine_value 1 f y b ∧
      has_spine_value R (dirDeriv (radialDir n) z) y
        (((k : ℝ) - 1)⁻¹ • b)) ∧
    (∀ y ∈ B, has_spine_value R (weightedHessian z) y 0) := by
  intro R B
  have hR : R ≤ 1 := by norm_num [R]
  have hsub : cylinder n R ⊆ cylinder n 1 :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  have hH := weightedHessian_spine_zero_of_cylHolder hα (by norm_num : 0 < R)
    (hz.mono hsub) hgrad hhess
  refine ⟨translation_spine_trace_c1_holder_of_gradient hα hα₁ hz hgrad, ?_, hH⟩
  intro y hy
  obtain ⟨b, hb⟩ := exists_forcing_spine_value hα hα₁ hf (Metric.ball_subset_ball hR hy)
  exact ⟨b, hb, translation_radial_trace_of_weightedHessian_zero k hk R z f y b
    (fun p hp => hEq p (hsub hp)) (hb.restrict_radius hR) (hH y hy)⟩

end Schauder
