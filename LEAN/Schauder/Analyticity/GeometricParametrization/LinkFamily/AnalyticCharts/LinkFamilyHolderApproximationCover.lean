import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Fixed chart weights and coordinate cutoffs for smoothing normal fields -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The images of the open chart cores admit a subordinate smooth partition
of unity. In each coordinate space a fixed smooth cutoff is identically one
near the closed core and compactly supported in the open doubled ball. Both
choices depend only on the cover. -/
theorem AnnularChartCover.exists_holderApproximationCover (C : AnnularChartCover A) :
    letI := A.chartedSpace
    ∃ (ρ : SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, Vec l)) Γ (univ : Set Γ))
      (χ : Fin C.count → Vec l → ℝ),
      ρ.IsSubordinate (fun j => A.param (C.index j) '' ball (C.center j) (C.radius j)) ∧
      (∀ θ : Γ, ∑ j, ρ j θ = 1) ∧
      ∀ j, ContDiff ℝ ∞ (χ j) ∧ range (χ j) ⊆ Icc (0 : ℝ) 1 ∧
        EqOn (χ j) (fun _ => 1) (closedBall (C.center j) (C.radius j)) ∧
        (∀ x ∈ closedBall (C.center j) (C.radius j), ∀ᶠ y in 𝓝 x, χ j y = 1) ∧
        HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ ball (C.center j) (2 * C.radius j) := by
  letI := A.chartedSpace
  letI := A.isManifold
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let U (j : Fin C.count) : Set Γ := A.param (C.index j) '' ball (C.center j) (C.radius j)
  have hcore (j : Fin C.count) : closedBall (C.center j) (C.radius j) ⊆
      ball (C.center j) (2 * C.radius j) :=
    closedBall_subset_ball (by linarith only [(C.good j).1])
  have hsource (j : Fin C.count) : ball (C.center j) (2 * C.radius j) ⊆
      (A.param (C.index j)).source := ball_subset_closedBall.trans (C.good j).2
  have hOpen (j : Fin C.count) : IsOpen (U j) :=
    (A.param (C.index j)).isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans ((hcore j).trans (hsource j)))
  have hCover : (univ : Set Γ) ⊆ ⋃ j, U j := by
    intro θ _
    obtain ⟨j, hj⟩ := C.covers θ
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Vec l)) isClosed_univ U hOpen hCover
  choose χ hχ hRange hOne hCompact hSupport using fun j =>
    (isCompact_closedBall (C.center j) (C.radius j)).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (hcore j)
  refine ⟨ρ, χ, hρ, ?_, ?_⟩
  · intro θ
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ θ)
  · intro j
    exact ⟨hχ j, hRange j, fun x hx => (hOne j x hx).self_of_nhds,
      hOne j, hCompact j, hSupport j⟩

end

end Schauder.Analyticity
