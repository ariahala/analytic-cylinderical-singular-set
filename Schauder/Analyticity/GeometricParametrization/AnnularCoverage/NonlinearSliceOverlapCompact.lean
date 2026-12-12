import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceFiniteCover

/-! # Common perturbation and solution radii on a compact set -/

namespace Schauder.Analyticity

open Metric Set

/-- A monotone local property on model-centered solution balls has a common
perturbation tolerance and solution radius on a compact set. -/
theorem exists_uniform_radius_of_local_model_balls {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y]
    (K : Set X) (hK : IsCompact K) (m : X → Y) (Good : ℝ → X → Y → Y → Prop)
    (hmono : ∀ {ε ε' x z z'}, ε' ≤ ε → Good ε x z z' → Good ε' x z z')
    (hloc : ∀ x₀ ∈ K, ∃ (ε r : ℝ), 0 < ε ∧ 0 < r ∧
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U ∩ K,
        ∀ z ∈ ball (m x) r, ∀ z' ∈ ball (m x) r, Good ε x z z') :
    ∃ (ε r : ℝ), 0 < ε ∧ 0 < r ∧
      ∀ x ∈ K, ∀ z ∈ ball (m x) r, ∀ z' ∈ ball (m x) r, Good ε x z z' := by
  classical
  choose ε r hε hr U hU hSelf hGood using fun x : K => hloc x.val x.property
  obtain ⟨δ, hδ, patches, hCover, hBound⟩ :=
    exists_indexed_finset_subcover_with_le (fun _ : Unit => K) (fun _ => hK)
      (fun _ => U) (fun _ => hU) (fun _ => hSelf)
      (fun _ c => min (ε c) (r c)) (fun _ c => lt_min (hε c) (hr c))
  refine ⟨δ, δ, hδ, hδ, ?_⟩
  intro x hx z hz z' hz'
  have hxCover : x ∈ ⋃ c ∈ patches (), U c := hCover () hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hxCover
  obtain ⟨hcPatch, hxU⟩ := mem_iUnion.mp hc
  have hδr : δ ≤ r c := (hBound () c hcPatch).trans (min_le_right _ _)
  exact hmono ((hBound () c hcPatch).trans (min_le_left _ _))
    (hGood c x ⟨hxU, hx⟩ z (ball_subset_ball hδr hz) z' (ball_subset_ball hδr hz'))

end Schauder.Analyticity
