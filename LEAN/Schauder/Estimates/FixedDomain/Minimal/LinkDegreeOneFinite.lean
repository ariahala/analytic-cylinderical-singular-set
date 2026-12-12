import Schauder.MinimalFixedEstimate
import Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

/-! Finite dimensionality of the degree-one angular target. -/

namespace Schauder

open InnerProductSpace Set TopologicalSpace
open scoped InnerProductSpace

open private finite_of_orthonormal_subthreshold_eigenjets
  from Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan
open private secondCountableTopology_linkJets
  from Schauder.Geometry.Link.Spectral.LinkSpectralCountability

/-- The eigenspace at the degree-one threshold is finite dimensional. -/
theorem finiteDimensional_linkDegreeOneSubspace {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    FiniteDimensional ℝ (linkDegreeOneSubspace A k) := by
  classical
  let μ := (k : ℝ) - 1
  let E : Submodule ℝ (LinkJetL2 A 0) :=
    { carrier := linkEigenJets A μ
      zero_mem' := zero_mem_linkEigenJets A hsphere μ
      add_mem' := fun {x y} hx hy => by
        simpa only [one_smul] using
          linear_combination_mem_linkEigenJets A hsphere μ x y hx hy 1 1
      smul_mem' := fun a x hx => by
        simpa only [zero_smul, add_zero] using
          linear_combination_mem_linkEigenJets A hsphere μ x 0 hx
            (zero_mem_linkEigenJets A hsphere μ) a 0 }
  let _ := secondCountableTopology_linkJets (s := 0) A
  let u (j : ℕ) : LinkJetL2 A 0 := (denseSeq E j).val
  let I := {j | gramSchmidtNormed ℝ u j ≠ 0}
  let b (j : I) : LinkJetL2 A 0 := gramSchmidtNormed ℝ u j.val
  have hb : Orthonormal ℝ b := gramSchmidtNormed_orthonormal' (𝕜 := ℝ) u
  have hspanE : Submodule.span ℝ (range u) ≤ E :=
    Submodule.span_le.mpr (by rintro v ⟨j, rfl⟩; exact (denseSeq E j).property)
  have hnormedE : Submodule.span ℝ (range (gramSchmidtNormed ℝ u)) ≤ E := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact hspanE
  have hbE (j : I) : b j ∈ linkEigenJets A μ :=
    hnormedE (Submodule.subset_span (mem_range_self j.val))
  let _ : Finite I :=
    finite_of_orthonormal_subthreshold_eigenjets A hsphere b (fun _ => μ) hb
      (fun j => ⟨le_rfl, hbE j⟩)
  let C := Submodule.span ℝ (range b)
  let _ : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (finite_range b)
  have hclosed : IsClosed (C : Set (LinkJetL2 A 0)) := C.isClosed_of_finiteDimensional
  have hspan : Submodule.span ℝ (range (gramSchmidtNormed ℝ u)) ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : gramSchmidtNormed ℝ u j = 0
    · rw [hj]
      exact C.zero_mem
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  rw [span_gramSchmidtNormed_range, span_gramSchmidt] at hspan
  apply Submodule.finiteDimensional_of_le (S₂ := C)
  apply Submodule.topologicalClosure_minimal _ _ hclosed
  apply Submodule.span_le.mpr
  intro v hv
  exact (denseRange_denseSeq E).induction_on (p := fun x : E => x.val ∈ C) ⟨v, hv⟩
    (hclosed.preimage continuous_subtype_val)
    (fun j => hspan (Submodule.subset_span (mem_range_self j)))

end Schauder
