import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel

/-!
# Uniqueness of the normalized link parameter

Two witnesses have the same angular `L²` representative. Subtracting their
orthogonality conditions puts the difference of their parameters in both the
degree-one subspace and its orthogonal complement.
-/

namespace Schauder.Analyticity

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A smooth height has at most one normalized degree-one parameter. -/
theorem normalizedLinkParameter_unique
    (v : SmoothNormalSection A) (b₁ b₂ : ↥(linkDegreeOneSubspace A k))
    (h₁ : normalizedLinkParameter A k v b₁)
    (h₂ : normalizedLinkParameter A k v b₂) : b₁ = b₂ := by
  obtain ⟨w₁, hrep₁, horth₁⟩ := h₁
  obtain ⟨w₂, hrep₂, horth₂⟩ := h₂
  have hw : w₁ = w₂ := by
    apply PiLp.ext
    intro t
    apply MeasureTheory.Lp.ext
    filter_upwards [hrep₁ t, hrep₂ t] with p hp₁ hp₂
    exact hp₁.trans hp₂.symm
  have horth : b₁.val - b₂.val ∈ (linkDegreeOneSubspace A k)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h₁ := horth₁ u hu
    have h₂ := horth₂ u hu
    rw [inner_sub_right] at h₁ h₂ ⊢
    rw [← hw] at h₂
    linear_combination h₂ - h₁
  have hmem : b₁.val - b₂.val ∈ linkDegreeOneSubspace A k :=
    (linkDegreeOneSubspace A k).sub_mem b₁.property b₂.property
  rw [Submodule.mem_orthogonal] at horth
  have hinner := horth (b₁.val - b₂.val) hmem
  have hzero : b₁.val - b₂.val = 0 := inner_self_eq_zero.mp hinner
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- The height map of a normalized link chart is injective. -/
theorem NormalizedLinkChart.height_injective (chart : NormalizedLinkChart A k) :
    Function.Injective chart.height := by
  intro b₁ b₂ hheight
  apply Subtype.ext
  exact normalizedLinkParameter_unique (A := A) (k := k)
    (chart.height b₁) b₁.val b₂.val
    (chart.parameter b₁) (by simpa [hheight] using chart.parameter b₂)

end Schauder.Analyticity
