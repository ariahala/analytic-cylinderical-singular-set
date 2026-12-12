import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalIntersection
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceFiniteCover

/-! # The compact physical core of a unit annulus -/

namespace Schauder.Analyticity

open Metric Set

/-- The closed radial interval, whole link, and closed spine ball in the
physical parameters of the unit-annulus intersection. -/
noncomputable def unitAnnulusClosedPhysicalCore {d : ℕ} (Γ : Set (Vec d)) (n : ℕ)
    (rMin rMax baseRadius : ℝ) : Set (UnitAnnulusPhysicalBase Γ n) :=
  Icc rMin rMax ×ˢ (univ ×ˢ closedBall (0 : Vec n) baseRadius)

theorem isCompact_unitAnnulusClosedPhysicalCore {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (n : ℕ) (rMin rMax baseRadius : ℝ) :
    IsCompact (unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  exact isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))

/-- A monotone property that holds locally on a compact set below a
point-dependent positive threshold holds below one common threshold. -/
theorem exists_uniform_threshold_of_local_open {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (Good : ℝ → X → Prop)
    (hmono : ∀ {ε ε' x}, ε' ≤ ε → Good ε x → Good ε' x)
    (hloc : ∀ x₀ ∈ K, ∃ ε : ℝ, 0 < ε ∧
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U ∩ K, Good ε x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, Good ε x := by
  classical
  choose ε hε U hU hSelf hGood using fun x : K => hloc x.val x.property
  obtain ⟨δ, hδ, patches, hCover, hBound⟩ :=
    exists_indexed_finset_subcover_with_le (fun _ : Unit => K) (fun _ => hK)
      (fun _ => U) (fun _ => hU) (fun _ => hSelf) (fun _ => ε) (fun _ => hε)
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have hxCover : x ∈ ⋃ c ∈ patches (), U c := hCover () hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hxCover
  obtain ⟨hcPatch, hxU⟩ := mem_iUnion.mp hc
  exact hmono (hBound () c hcPatch) (hGood c x ⟨hxU, hx⟩)

end Schauder.Analyticity
