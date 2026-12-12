import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Analytic implicit graph on a Banach complement

Applying the analytic inverse function theorem to `(b, x) ↦ (b, F (b, x))`
parametrizes the zero set of `F` near the origin. When the joint derivative
only sees the complement variable, the graph has zero derivative at the origin.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology ContDiff

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The zero set of an analytic map with joint derivative `(b,x) ↦ L x`, for a
Banach isomorphism `L`, is locally a unique analytic graph tangent to `E × {0}`. -/
theorem exists_analytic_implicitGraph (F : E × X → Y) (L : X ≃L[ℝ] Y)
    (hF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hDF : HasFDerivAt F (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E X)) 0) :
    ∃ H : E → X, H 0 = 0 ∧ AnalyticAt ℝ H 0 ∧ HasFDerivAt H (0 : E →L[ℝ] X) 0 ∧
      (∀ᶠ b in 𝓝 0, F (b, H b) = 0) ∧
      (∀ᶠ p in 𝓝 (0 : E × X), F p = 0 ↔ p.2 = H p.1) := by
  let G : E × X → E × Y := fun p ↦ (p.1, F p)
  let D := (ContinuousLinearEquiv.refl ℝ E).prodCongr L
  have hG0 : G 0 = 0 := Prod.ext rfl hF0
  have hG : ContDiffAt ℝ ω G 0 := contDiffAt_fst.prodMk hF.contDiffAt
  have hDG : HasFDerivAt G D.toContinuousLinearMap 0 := hasFDerivAt_fst.prodMk hDF
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let J := hG.localInverse hDG hn
  have hJ0 : J 0 = 0 := hG0 ▸ hG.localInverse_apply_image hDG hn
  have hJ : AnalyticAt ℝ J 0 := hG0 ▸ (hG.to_localInverse hDG hn).analyticAt
  have hDG' := hG.hasStrictFDerivAt hDG hn
  have hDJ : HasFDerivAt J D.symm.toContinuousLinearMap 0 :=
    hG0 ▸ hDG'.to_localInverse.hasFDerivAt
  have hleft : ∀ᶠ p in 𝓝 0, J (G p) = p := hDG'.eventually_left_inverse
  have hright : ∀ᶠ q in 𝓝 0, G (J q) = q := hG0 ▸ hDG'.eventually_right_inverse
  let i := ContinuousLinearMap.inl ℝ E Y
  let H : E → X := fun b ↦ (J (i b)).2
  have hJi : AnalyticAt ℝ J (i 0) := by simpa only [map_zero] using hJ
  have hDJi : HasFDerivAt J D.symm.toContinuousLinearMap (i 0) := by
    simpa only [map_zero] using hDJ
  refine ⟨H, ?_, analyticAt_snd.comp (hJi.comp (i.analyticAt 0)), ?_, ?_⟩
  · change (J (i 0)).2 = 0
    rw [map_zero, hJ0]
    rfl
  · have hD := hasFDerivAt_snd.comp 0 (hDJi.comp 0 i.hasFDerivAt)
    have hz : (ContinuousLinearMap.snd ℝ E X).comp (D.symm.toContinuousLinearMap.comp i) = 0 := by
      ext b
      exact map_zero L.symm
    rw [hz] at hD
    exact hD
  · have hi : Tendsto i (𝓝 0) (𝓝 0) := i.continuous.tendsto' _ _ (map_zero i)
    have hsol : ∀ᶠ b in 𝓝 0, F (b, H b) = 0 := by
      filter_upwards [hi.eventually hright] with b hb
      have hfst : (J (i b)).1 = b := congrArg Prod.fst hb
      have hsnd : F (J (i b)) = 0 := congrArg Prod.snd hb
      have hpair : (b, H b) = J (i b) := Prod.ext hfst.symm rfl
      exact (congrArg F hpair).trans hsnd
    refine ⟨hsol, ?_⟩
    filter_upwards [hleft, (continuous_fst.tendsto (0 : E × X)).eventually hsol] with p hp hbp
    constructor
    · intro hFp
      have hGp : G p = i p.1 := Prod.ext rfl hFp
      exact congrArg Prod.snd ((congrArg J hGp).symm.trans hp).symm
    · intro hx
      have hpair : p = (p.1, H p.1) := Prod.ext rfl hx
      exact (congrArg F hpair).trans hbp

end Schauder.Analyticity
