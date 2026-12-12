import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalSliceEmbedding
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessReverseCoverage
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.TheoremALocalConclusion

/-! # The restriction of Simon's slice and stratum to a smaller box -/

namespace Schauder.Analyticity

open Metric Set

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {σ τS K ε ρ : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- Inside the final box, off-graph support is regular by the original Simon
annular comparison at the nearest stratum point. -/
theorem SimonData.regular_of_support_small_box_of_off_graph
    (h : SimonData chart M Φ b σ τS K ε bounds) (hρ : 0 < ρ) (hρS : ρ ≤ τS / 64)
    {x : Vec (d + n)} (hx : x ∈ (weight M).support)
    (hbox : splitCoords d n x ∈ box d n (ρ / 2))
    (hoff : (splitCoords d n x).1 ≠ Φ (splitCoords d n x).2) :
    x ∈ regularSet (k + n) (weight M).support := by
  have hτS : 0 < τS := by linarith only [hρ, hρS]
  have hradius : ρ / 2 ≤ τS / 128 := by linarith only [hρS]
  have hsmall : splitCoords d n x ∈ box d n (τS / 128) :=
    ⟨ball_subset_ball hradius hbox.1, ball_subset_ball hradius hbox.2⟩
  apply h.mem_regularSet_of_mem_support_small_box_of_not_mem_stratum hτS hsmall hx
  intro hDensity
  have hρ' : ρ ≤ τS := by linarith only [hρS, hτS]
  have hgraph := (h.density_eq_graph_on_smaller_box hρ hρ').subset
    ⟨⟨x, hDensity, rfl⟩, hbox⟩
  obtain ⟨⟨y, _, hy⟩, _⟩ := hgraph
  exact hoff ((congrArg Prod.fst hy).symm.trans (congrArg Φ (congrArg Prod.snd hy)))

/-- On a radius allowed by nearest-stratum regularity, the two analytic traces
and singularity on the graph suffice for the local conclusion of Theorem A. -/
theorem SimonData.analyticCylindricalStratum_of_singular_graph
    (h : SimonData chart M Φ b σ τS K ε bounds) (hρ : 0 < ρ) (hρS : ρ ≤ τS / 64)
    (hΦ : AnalyticOnNhd ℝ Φ (ball 0 ρ))
    (hb : AnalyticOnNhd ℝ (fun y => (b y).val) (ball 0 ρ))
    (hsingular : ∀ y, (Φ y, y) ∈ box d n (ρ / 2) →
      (splitCoords d n).symm (Φ y, y) ∉ regularSet (k + n) (weight M).support) :
    AnalyticCylindricalStratum chart M Φ b ρ := by
  have hτS : 0 < τS := by linarith only [hρ, hρS]
  exact h.analyticCylindricalStratum_of_local_geometry hρ (by linarith only [hρS, hτS])
    hΦ hb hsingular (fun _ hx hbox hoff => h.regular_of_support_small_box_of_off_graph hρ hρS hx hbox hoff)

variable [CompactSpace Γ] {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {τ R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The parametrized punctured slice and the spine graph, restricted as in
Lemma 2.7, both lie in the support in the smaller box. -/
theorem SimonPhysicalSlice.restricted_slice_union_stratum_subset_support
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (h : SimonData chart M Φ b σ τS K ε bounds) (hρ : 0 < ρ) (hρS : ρ ≤ τS) :
    (P.parametrization '' {z | z.1.val ∈ cylinder n ρ} ∪ stratumGraph Φ ρ) ∩
      box d n (ρ / 4) ⊆ (splitCoords d n '' (weight M).support) ∩ box d n (ρ / 4) := by
  rintro p ⟨hp, hbox⟩
  refine ⟨?_, hbox⟩
  rcases hp with hSlice | hGraph
  · obtain ⟨z, _, rfl⟩ := hSlice
    obtain ⟨x, ⟨hx, _⟩, he⟩ := P.range_parametrization_subset_regular (mem_range_self z)
    exact ⟨x, hx, he⟩
  · have hrad : ρ / 4 ≤ ρ / 2 := by linarith only [hρ]
    have hhalf : p ∈ box d n (ρ / 2) :=
      ⟨ball_subset_ball hrad hbox.1, ball_subset_ball hrad hbox.2⟩
    obtain ⟨⟨x, hx, he⟩, _⟩ :=
      (h.density_eq_graph_on_smaller_box hρ hρS).symm.subset ⟨hGraph, hhalf⟩
    exact ⟨x, hx.1, he⟩

/-- The support identity of Lemma 2.7 reduces to covering the off-graph points
by the slice with parameters on the specified small punctured cylinder. -/
theorem SimonPhysicalSlice.restricted_support_eq_iff_off_graph_covered
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (h : SimonData chart M Φ b σ τS K ε bounds) (hρ : 0 < ρ) (hρS : ρ ≤ τS) :
    (splitCoords d n '' (weight M).support) ∩ box d n (ρ / 4) =
      (P.parametrization '' {z | z.1.val ∈ cylinder n ρ} ∪ stratumGraph Φ ρ) ∩ box d n (ρ / 4) ↔
    ((splitCoords d n '' (weight M).support) ∩ box d n (ρ / 4)) \ stratumGraph Φ ρ ⊆
      P.parametrization '' {z | z.1.val ∈ cylinder n ρ} := by
  constructor
  · intro heq p hp
    exact ((heq.subset hp.1).1).resolve_right hp.2
  · intro hcover
    refine Subset.antisymm ?_ (P.restricted_slice_union_stratum_subset_support h hρ hρS)
    intro p hp
    refine ⟨?_, hp.2⟩
    by_cases hgraph : p ∈ stratumGraph Φ ρ
    · exact Or.inr hgraph
    · exact Or.inl (hcover ⟨hp, hgraph⟩)

end Schauder.Analyticity
