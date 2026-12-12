import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffTruncatedGradient

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- Removing square times in `(0, ε]` from the directional gradient integral
costs at most a constant times `ε`, uniformly in the spatial point. -/
theorem norm_heatScalarCutoff_gradient_truncation_error_le
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {B : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (x e : Vec d) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let q (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
    let M₁ := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
    ‖(∫ s in Ioc (0 : ℝ) 1, q s) - (∫ s in Ioc ε 1, q s)‖ ≤
      2 * M₁ * (B : ℝ) * ‖e‖ * ε := by
  let q (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
  let M₁ := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  change ‖(∫ s in Ioc (0 : ℝ) 1, q s) - (∫ s in Ioc ε 1, q s)‖ ≤
    2 * M₁ * (B : ℝ) * ‖e‖ * ε
  have hopen : IntegrableOn q (Ioo (0 : ℝ) 1) :=
    (integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime hF hB x e).1
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
    rw [ae_iff]
    simp
  have hsets : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 := by
    filter_upwards [hne] with s hs₁
    exact ⟨fun hs => ⟨hs.1, hs.2.le⟩, fun hs => ⟨hs.1, lt_of_le_of_ne hs.2 hs₁⟩⟩
  have hwhole : IntegrableOn q (Ioc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set hsets]
    exact hopen
  have hupper : IntegrableOn q (Ioc ε 1) :=
    hwhole.mono_set fun _ hs => ⟨hε₀.trans_lt hs.1, hs.2⟩
  have htrunc : IntegrableOn q (Ioc (0 : ℝ) ε) ∧
      (∫ s in Ioc (0 : ℝ) ε, ‖q s‖) ≤ ε * (2 * (B : ℝ) * ‖e‖ * M₁) :=
    integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_truncated
      hF hB x e ε hε₀ hε₁
  have hdisj : Disjoint (Ioc (0 : ℝ) ε) (Ioc ε 1) := by
    refine Set.disjoint_left.mpr ?_
    intro s hlower hupper
    exact (not_lt_of_ge hlower.2) hupper.1
  have hunion : Ioc (0 : ℝ) ε ∪ Ioc ε 1 = Ioc 0 1 := by
    ext s
    constructor
    · rintro (hlower | hupper)
      · exact ⟨hlower.1, hlower.2.trans hε₁⟩
      · exact ⟨hε₀.trans_lt hupper.1, hupper.2⟩
    · intro hs
      rcases le_or_gt s ε with hle | hgt
      · exact Or.inl ⟨hs.1, hle⟩
      · exact Or.inr ⟨hgt, hs.2⟩
  have hsplit : (∫ s in Ioc (0 : ℝ) 1, q s) =
      (∫ s in Ioc (0 : ℝ) ε, q s) + (∫ s in Ioc ε 1, q s) := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioc htrunc.1 hupper
  rw [hsplit, add_sub_cancel_right]
  calc
    ‖∫ s in Ioc (0 : ℝ) ε, q s‖ ≤ ∫ s in Ioc (0 : ℝ) ε, ‖q s‖ :=
      norm_integral_le_integral_norm q
    _ ≤ ε * (2 * (B : ℝ) * ‖e‖ * M₁) := htrunc.2
    _ = 2 * M₁ * (B : ℝ) * ‖e‖ * ε := by ring

end Schauder
