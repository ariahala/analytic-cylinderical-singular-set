import Schauder.Geometry.Link.Spectral.LinkSpectrum
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Countability of orthonormal angular systems in the link Sobolev carriers. -/

namespace Schauder

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem countable_orthonormal_index [SecondCountableTopology E]
    {b : ι → E} (hb : Orthonormal ℝ b) : Countable ι := by
  have hdist {x y : Set.range b} (hxy : x ≠ y) : 1 ≤ dist x y := by
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := y.property
    have hij : i ≠ j := by
      intro he
      apply hxy
      exact Subtype.ext (hi.symm.trans ((congrArg b he).trans hj))
    change 1 ≤ dist (x : E) (y : E)
    rw [← hi, ← hj, dist_eq_norm]
    have h := norm_sub_sq_real (b i) (b j)
    rw [hb.norm_eq_one i, hb.norm_eq_one j, hb.inner_eq_zero hij] at h
    nlinarith [norm_nonneg (b i - b j)]
  let _ : DiscreteTopology (Set.range b) := discreteTopology_iff_isOpen_singleton.mpr (by
    intro x
    rw [Metric.isOpen_iff]
    intro y hy
    have hyx : y = x := mem_singleton_iff.mp hy
    subst y
    refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    by_contra h
    exact (not_lt_of_ge (hdist (mem_singleton_iff.not.mp h))) hz)
  have : Countable (Set.range b) := separableSpace_iff_countable.mp inferInstance
  let f (i : ι) : Set.range b := ⟨b i, mem_range_self i⟩
  apply Function.Injective.countable (f := f)
  intro i j h
  by_contra hn
  have he : b i = b j := congrArg Subtype.val h
  have hz := hb.inner_eq_zero hn
  rw [he, real_inner_self_eq_norm_sq, hb.norm_eq_one] at hz
  norm_num at hz

set_option synthInstance.maxHeartbeats 120000 in
private theorem secondCountableTopology_linkJets {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) : SecondCountableTopology (LinkJetL2 A s) := by
  let _ : Countable (LinkJetIndex A s) := inferInstance
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : IsSeparable (volume : Measure (Vec l)) := inferInstance
  let _ : SecondCountableTopology (Lp (Vec d) 2 (volume : Measure (Vec l))) :=
    Lp.SecondCountableTopology
  exact PiLp.secondCountableTopology (p := 2) (β := fun _ : LinkJetIndex A s =>
    Lp (Vec d) 2 (volume : Measure (Vec l)))

/-- Every orthonormal family in the angular jet space is countable, in
particular the eigenfamilies used for the link's angular truncations. -/
theorem LinkAtlas.countable_orthonormal_linkJets {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {b : ι → LinkJetL2 A s} (hb : Orthonormal ℝ b) : Countable ι := by
  let _ := secondCountableTopology_linkJets (s := s) A
  exact countable_orthonormal_index hb

/-- A sequence of smooth high eigenjets still spans the entire high
block after closure. The eigenvalues are retained in the sequence. -/
theorem exists_dense_superlinear_eigenjet_sequence {l d k : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {γ : ℝ} (hγ : is_spectral_exponent A k γ) :
    ∃ (μ : ℕ → ℝ) (u : ℕ → LinkJetL2 A 0),
      (∀ i, (k : ℝ) - 1 < μ i ∧ u i ∈ linkEigenJets A (μ i)) ∧
      (Submodule.span ℝ (range u)).topologicalClosure = superlinearSubspace A k := by
  classical
  let _ := secondCountableTopology_linkJets (s := 0) A
  let S := {v : LinkJetL2 A 0 | ∃ μ : ℝ, (k : ℝ) - 1 < μ ∧ v ∈ linkEigenJets A μ}
  obtain ⟨_, μ₀, hμ₀, ⟨u₀, hu₀, _⟩, _⟩ := hγ.1
  let _ : Nonempty S := ⟨⟨u₀, μ₀, hμ₀, hu₀⟩⟩
  let b := denseSeq S
  let u (i : ℕ) := (b i).val
  choose μ hμ hEig using fun i => (b i).property
  refine ⟨μ, u, fun i => ⟨hμ i, hEig i⟩, ?_⟩
  let F := (Submodule.span ℝ (range u)).topologicalClosure
  change F = (Submodule.span ℝ S).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono (Submodule.span_mono _)
    rintro _ ⟨i, rfl⟩
    exact (b i).property
  · apply Submodule.topologicalClosure_minimal _ _ isClosed_closure
    apply Submodule.span_le.mpr
    intro v hv
    have hDense := denseRange_denseSeq S
    exact hDense.induction_on (p := fun w : S => w.val ∈ F) ⟨v, hv⟩
      (isClosed_closure.preimage continuous_subtype_val) (fun i =>
        Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i)))

end Schauder
