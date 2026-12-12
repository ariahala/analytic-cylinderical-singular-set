import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

-- Reuse the first-derivative operator-space instances when forming the
-- second derivative, rather than synthesizing the full tower at each use.
noncomputable local instance {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

noncomputable local instance {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

/-- On a fixed compact chart piece, the sum of the norms of the first two
derivatives of the operator-valued family is bounded above by a nonnegative
constant. This bound is local to the piece. These derivatives occur as
coefficients of lower-order terms when differentiating a fixed-section
identity twice. -/
theorem exists_bound_projection_fderiv_fderiv_on_compact {l d : ℕ}
    {U K : Set (Vec l)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : Vec l → Vec d →L[ℝ] Vec d) (hP : ContDiffOn ℝ 2 P U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ P x‖ + ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ C := by
  let g : Vec l → ℝ := fun x =>
    ‖fderiv ℝ P x‖ + ‖fderiv ℝ (fderiv ℝ P) x‖
  have hg : ContinuousOn g U := by
    intro x hx
    have hPx : ContDiffAt ℝ 2 P x := hP.contDiffAt (hU.mem_nhds hx)
    have hP₁ : ContDiffAt ℝ 1 (fderiv ℝ P) x :=
      hPx.fderiv_right (by decide)
    have hP₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ P)) x :=
      hP₁.fderiv_right (by decide)
    have h₁ : ContinuousAt (fun y => ‖fderiv ℝ P y‖) x :=
      hP₁.continuousAt.norm
    have h₂ : ContinuousAt (fun y => ‖fderiv ℝ (fderiv ℝ P) y‖) x :=
      hP₂.continuousAt.norm
    exact (h₁.add h₂).continuousWithinAt
  have hgK : ContinuousOn g K := hg.mono hKU
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hgK).bddAbove
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro x hx
  have hgb : g x ≤ b := hb (show g x ∈ g '' K from ⟨x, hx, rfl⟩)
  change g x ≤ max b 0
  exact hgb.trans (le_max_left _ _)

end Schauder
