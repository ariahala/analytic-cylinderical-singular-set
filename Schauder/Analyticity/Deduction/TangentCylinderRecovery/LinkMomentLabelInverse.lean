import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Analytic recovery of a link label from its moments

The inverse function theorem gives one decoder for the whole small parameter ball.
Analyticity of the observed moments then gives analyticity of the original labels.
-/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff Topology

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An analytic moment map with invertible derivative at zero has a single analytic
decoder at the moment values of all labels in a sufficiently small ball. -/
theorem exists_analytic_linkMomentDecoder [CompleteSpace W] (m : V → W) (L : V ≃L[ℝ] W)
    (hm : AnalyticAt ℝ m 0) (hDm : HasFDerivAt m L.toContinuousLinearMap 0) :
    ∃ (D : W → V) (r : ℝ), 0 < r ∧
      ∀ b ∈ Metric.ball 0 r, D (m b) = b ∧ AnalyticAt ℝ D (m b) := by
  have hm' : ContDiffAt ℝ ω m 0 := hm.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let D := hm'.localInverse hDm hn
  have hD : AnalyticAt ℝ D (m 0) := (hm'.to_localInverse hDm hn).analyticAt
  obtain ⟨s, hs, hDs⟩ := hD.exists_ball_analyticOnNhd
  have hnear : ∀ᶠ b in 𝓝 (0 : V), m b ∈ Metric.ball (m 0) s :=
    hm.continuousAt (Metric.ball_mem_nhds _ hs)
  have hleft : ∀ᶠ b in 𝓝 (0 : V), D (m b) = b :=
    (hm'.hasStrictFDerivAt hDm hn).eventually_left_inverse
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hleft.and hnear)
  exact ⟨D, r, hr, fun b hb ↦ ⟨(hball b hb).1, hDs (m b) (hball b hb).2⟩⟩

/-- A continuous linear left inverse to the derivative suffices to construct an
analytic decoder, by first projecting the moment map back to the label space. -/
theorem exists_analytic_linkMomentDecoder_of_hasLeftInverse (m : V → W) (L : V →L[ℝ] W)
    (hm : AnalyticAt ℝ m 0) (hDm : HasFDerivAt m L 0) (hL : L.HasLeftInverse) :
    ∃ (D : W → V) (r : ℝ), 0 < r ∧
      ∀ b ∈ Metric.ball 0 r, D (m b) = b ∧ AnalyticAt ℝ D (m b) := by
  obtain ⟨P, hP⟩ := hL
  have hPL : P.comp L = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap := by
    ext b
    exact hP b
  have hDm' := P.hasFDerivAt.comp 0 hDm
  rw [hPL] at hDm'
  obtain ⟨D, r, hr, hD⟩ := exists_analytic_linkMomentDecoder (P ∘ m)
    (ContinuousLinearEquiv.refl ℝ V) ((P.analyticAt (m 0)).comp hm) hDm'
  refine ⟨D ∘ P, r, hr, fun b hb ↦ ?_⟩
  have hDb : AnalyticAt ℝ D (P (m b)) := (hD b hb).2
  exact ⟨(hD b hb).1, hDb.comp (P.analyticAt (m b))⟩

/-- For a finite-dimensional space of observed moments, injectivity of the derivative
suffices for analytic decoding. -/
theorem exists_analytic_linkMomentDecoder_of_injective [FiniteDimensional ℝ W]
    (m : V → W) (L : V →L[ℝ] W)
    (hm : AnalyticAt ℝ m 0) (hDm : HasFDerivAt m L 0) (hL : Function.Injective L) :
    ∃ (D : W → V) (r : ℝ), 0 < r ∧
      ∀ b ∈ Metric.ball 0 r, D (m b) = b ∧ AnalyticAt ℝ D (m b) :=
  exists_analytic_linkMomentDecoder_of_hasLeftInverse m L hm hDm
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hL)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If an analytic observation agrees pointwise with the moments of small labels,
the labels are analytic on the observation domain. No regularity of the labels
is assumed. -/
theorem analyticOnNhd_linkLabel_of_linkMoments [CompleteSpace W] (m : V → W) (L : V ≃L[ℝ] W)
    (hm : AnalyticAt ℝ m 0) (hDm : HasFDerivAt m L.toContinuousLinearMap 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (signal : E → W) (b : E → V) {s : Set E},
      IsOpen s → AnalyticOnNhd ℝ signal s →
      (∀ y ∈ s, b y ∈ Metric.ball 0 r) →
      (∀ y ∈ s, signal y = m (b y)) → AnalyticOnNhd ℝ b s := by
  obtain ⟨D, r, hr, hD⟩ := exists_analytic_linkMomentDecoder m L hm hDm
  refine ⟨r, hr, fun signal b s hs hsignal hb hmoment ↦ ?_⟩
  have hcomp : AnalyticOnNhd ℝ (D ∘ signal) s := by
    intro y hy
    have hDy : AnalyticAt ℝ D (signal y) := hmoment y hy ▸ (hD (b y) (hb y hy)).2
    exact hDy.comp (hsignal y hy)
  refine AnalyticOnNhd.congr hs hcomp fun y hy ↦ ?_
  rw [Function.comp_apply, hmoment y hy]
  exact (hD (b y) (hb y hy)).1

omit [CompleteSpace V] in
/-- A label in the zero-dimensional case is identically zero, hence analytic. -/
theorem analyticOnNhd_linkLabel_of_subsingleton [Subsingleton V] (b : E → V) (s : Set E) :
    AnalyticOnNhd ℝ b s := by
  have hb : b = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  rw [hb]
  exact fun _ _ ↦ analyticAt_const

end Schauder.Analyticity
