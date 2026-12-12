import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.StationaryLowModeWeakFromClassical
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands

/-! # The low weak equations from canonical mixed bounds -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- Finite canonical mixed norms and the translation anchor supply the
pointwise bounds needed to pass the two classical low equations across the spine. -/
theorem lowMode_weak_of_cylMinimalXYOn (A : LinkAtlas l Γ) {k : ℕ} (hk : 2 ≤ k) (α : ℝ≥0)
    {zH QH : Point n → LinkSobolev A s}
    {z₀ Q₀ : Point n → Vec d} {z₁ Q₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hX : cylMinimalXOn A k α 1 (cylinder n 1) zH z₀ z₁ U M H < ⊤)
    (hY : cylMinimalYOn A k α 1 (cylinder n 1) QH Q₀ Q₁ < ⊤)
    (hAnchor : cylSup 1 z₀ < ⊤)
    (hz₀ : ContDiffOn ℝ 2 z₀ (cylinder n 1)) (hz₁ : ContDiffOn ℝ 2 z₁ (cylinder n 1))
    (hEq₀ : ∀ p ∈ cylinder n 1, translationOp k z₀ p = p.1⁻¹ • Q₀ p)
    (hEq₁ : ∀ p ∈ cylinder n 1, degreeOneOp k z₁ p = (p.1 ^ 2)⁻¹ • Q₁ p) :
    translation_weak k z₀ Q₀ ∧ degree_one_weak k z₁ Q₁ := by
  obtain ⟨_, _, _, hD₀, _, hz₁Bound, hD₁, _⟩ :=
    cylMinimalXOn_summands_le A k α 1
      (le_refl (cylMinimalXOn A k α 1 (cylinder n 1) zH z₀ z₁ U M H))
  have hD₀Sup := cylSup_lt_top_of_cylHolder_lt_top (hD₀.trans_lt hX)
  have hz₁Sup := cylSup_lt_top_of_cylHolder_lt_top (hz₁Bound.trans_lt hX)
  have hD₁Sup := cylSup_lt_top_of_cylHolder_lt_top (hD₁.trans_lt hX)
  have hYsum : cylHolder α 1 QH + cylHolder α 1 Q₀ + cylHolder α 1 Q₁ < ⊤ := by
    simpa only [cylMinimalYOn, cylScaledHolderOn_one_cylinder] using hY
  obtain ⟨hQH₀, hQ₁⟩ := ENNReal.add_lt_top.mp hYsum
  have hQ₀Sup := cylSup_lt_top_of_cylHolder_lt_top (ENNReal.add_lt_top.mp hQH₀).2
  have hQ₁Sup := cylSup_lt_top_of_cylHolder_lt_top hQ₁
  exact ⟨translation_weak_of_classical hk hz₀ (fun _ => norm_le_toReal_cylSup hAnchor)
      (fun _ => norm_le_toReal_cylSup hD₀Sup) (fun _ => norm_le_toReal_cylSup hQ₀Sup) hEq₀,
    degree_one_weak_of_classical (by omega) hz₁ (fun _ => norm_le_toReal_cylSup hz₁Sup)
      (fun _ => norm_le_toReal_cylSup hD₁Sup) (fun _ => norm_le_toReal_cylSup hQ₁Sup) hEq₁⟩

/-- The unit mixed-and-anchor bound for the canonical initial fields has
the additive form used here. -/
theorem lowMode_weak_of_unitMixedBound (A : LinkAtlas l Γ) {k : ℕ} (hk : 2 ≤ k) (α : ℝ≥0)
    {zH QH : Point n → LinkSobolev A s}
    {z₀ Q₀ : Point n → Vec d} {z₁ Q₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {C : ℝ}
    (hX : cylMinimalXOn A k α 1 (cylinder n 1) zH z₀ z₁ U M H +
      (cylSup 1 zH + cylSup 1 z₀ + cylSup 1 (fun p => p.1 • z₁ p)) ≤ ENNReal.ofReal C)
    (hY : cylMinimalYOn A k α 1 (cylinder n 1) QH Q₀ Q₁ < ⊤)
    (hz₀ : ContDiffOn ℝ 2 z₀ (cylinder n 1)) (hz₁ : ContDiffOn ℝ 2 z₁ (cylinder n 1))
    (hEq₀ : ∀ p ∈ cylinder n 1, translationOp k z₀ p = p.1⁻¹ • Q₀ p)
    (hEq₁ : ∀ p ∈ cylinder n 1, degreeOneOp k z₁ p = (p.1 ^ 2)⁻¹ • Q₁ p) :
    translation_weak k z₀ Q₀ ∧ degree_one_weak k z₁ Q₁ := by
  obtain ⟨hXfin, hAnchors⟩ := ENNReal.add_lt_top.mp (hX.trans_lt ENNReal.ofReal_lt_top)
  have hAnchor := (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hAnchors).1).2
  exact lowMode_weak_of_cylMinimalXYOn A hk α hXfin hY hAnchor hz₀ hz₁ hEq₀ hEq₁

end Schauder.Analyticity
