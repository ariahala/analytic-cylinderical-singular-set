import Schauder.Basic
import Schauder.PDE.Heat.Convolution.HeatScalarSourceValueSegment

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem hasFDerivAt_of_unitSegment_integral_eq_sub (n m : ℕ) (Ω : Set (Vec n)) (hΩ : IsOpen Ω) (P : Vec n → Vec m) (G : Vec n → (Vec n →L[ℝ] Vec m)) (hG : ContinuousOn G Ω) (hseg : ∀ x ∈ Ω, ∀ y ∈ Ω, P y - P x = ∫ θ in (0 : ℝ)..1, G (x + θ • (y - x)) (y - x)) {x : Vec n} (hx : x ∈ Ω) : HasFDerivAt P (G x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ :=
    Metric.continuousAt_iff.mp (hG.continuousAt (hΩ.mem_nhds hx)) ε hε
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  filter_upwards [Metric.ball_mem_nhds x (lt_min hδ₁ hδ₂)] with y hy
  have hdist₁ : dist y x < δ₁ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
  have hdist₂ : dist y x < δ₂ :=
    lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
  have hyΩ : y ∈ Ω := hball (Metric.mem_ball.mpr hdist₂)
  let d : Vec n := y - x
  have hd : ‖d‖ < min δ₁ δ₂ := by
    simpa [d, dist_eq_norm] using Metric.mem_ball.mp hy
  have hpath (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
      dist (x + θ • d) x < min δ₁ δ₂ := by
    rw [dist_eq_norm]
    calc
      ‖x + θ • d - x‖ = |θ| * ‖d‖ := by
        calc
          ‖x + θ • d - x‖ = ‖θ • d‖ := by congr 1 <;> abel
          _ = |θ| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖d‖ := by
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) (norm_nonneg _)
      _ < min δ₁ δ₂ := by simpa using hd
  have hpathΩ : MapsTo (fun θ : ℝ => x + θ • d) (Set.Icc 0 1) Ω := by
    intro θ hθ
    exact hball (Metric.mem_ball.mpr (lt_of_lt_of_le (hpath θ hθ) (min_le_right _ _)))
  have hpathCont : ContinuousOn (fun θ : ℝ => x + θ • d) (Set.Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hGpath : ContinuousOn (fun θ : ℝ => G (x + θ • d)) (Set.Icc 0 1) :=
    hG.comp hpathCont hpathΩ
  have hconst : IntervalIntegrable (fun _ : ℝ => G x d) volume 0 1 :=
    intervalIntegrable_const
  have hpathInt : IntervalIntegrable
      (fun θ : ℝ => G (x + θ • d) d) volume 0 1 :=
    (hGpath.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have heq :
      P y - P x - G x d =
        ∫ θ in (0 : ℝ)..1, (G (x + θ • d) - G x) d := by
    calc
      P y - P x - G x d =
          (∫ θ in (0 : ℝ)..1, G (x + θ • d) d) -
            ∫ θ in (0 : ℝ)..1, G x d := by
          rw [hseg x hx y hyΩ, intervalIntegral.integral_const]
          simp only [sub_zero, one_smul]
          rfl
      _ = ∫ θ in (0 : ℝ)..1, (G (x + θ • d) - G x) d := by
          simpa only [ContinuousLinearMap.sub_apply] using
            (intervalIntegral.integral_sub hpathInt hconst).symm
  have hnorm : ‖P y - P x - G x d‖ ≤ ε * ‖d‖ := by
    rw [heq]
    calc
      ‖∫ θ in (0 : ℝ)..1, (G (x + θ • d) - G x) d‖ ≤
          (ε * ‖d‖) * |(1 : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro θ hθ
        have hθoc : θ ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hθ
        have hcloseθ := hclose (lt_of_lt_of_le
          (hpath θ ⟨hθoc.1.le, hθoc.2⟩) (min_le_left _ _))
        rw [dist_eq_norm] at hcloseθ
        calc
          ‖(G (x + θ • d) - G x) d‖ ≤
              ‖G (x + θ • d) - G x‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε * ‖d‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt hcloseθ) (norm_nonneg _)
      _ = ε * ‖d‖ := by simp
  simpa [d] using hnorm

end Schauder
