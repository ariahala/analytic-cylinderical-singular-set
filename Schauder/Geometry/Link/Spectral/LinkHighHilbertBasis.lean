import Schauder.Geometry.Link.Spectral.LinkHighEigenfamily
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Schauder

/-- The superlinear subspace has a Hilbert basis of smooth Jacobi eigenjets
with eigenvalues strictly above `k - 1`. -/
theorem exists_superlinear_hilbert_basis {l d k : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {γ : ℝ} (hγ : is_spectral_exponent A k γ) :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ),
      ∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i) := by
  obtain ⟨I, b, μ, hb, heigen, hspan⟩ :=
    exists_orthonormal_superlinear_eigenjet_family A hsphere hγ
  let E := LinkJetL2 A 0
  let S := superlinearSubspace A k
  have hb_mem (i : I) : b i ∈ S := by
    change b i ∈ superlinearSubspace A k
    rw [← hspan]
    exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨i, rfl⟩)
  let v : I → S := fun i => ⟨b i, hb_mem i⟩
  have hv : Orthonormal ℝ v := by
    rw [← S.subtypeₗᵢ.orthonormal_comp_iff]
    exact hb
  have hClosed : IsClosed (S : Set E) := isClosed_closure
  letI : CompleteSpace S := hClosed.completeSpace_coe
  let P := Submodule.span ℝ (Set.range v)
  have hcomp : (S.subtype : S → E) ∘ v = b := rfl
  have himage :
      (Subtype.val : S → E) '' (P : Set S) =
        (Submodule.span ℝ (Set.range b) : Set E) := by
    calc
      (Subtype.val : S → E) '' (P : Set S) = (P.map S.subtype : Set E) :=
        (Submodule.map_coe S.subtype P).symm
      _ = (Submodule.span ℝ (Set.range b) : Set E) := by
        change ((Submodule.span ℝ (Set.range v)).map S.subtype : Set E) = _
        rw [Submodule.map_span, ← Set.range_comp, hcomp]
  have hsp : ⊤ ≤ P.topologicalClosure := by
    intro x _
    change x ∈ closure (P : Set S)
    rw [hClosed.isClosedEmbedding_subtypeVal.isEmbedding.closure_eq_preimage_closure_image
      (P : Set S)]
    change (x : E) ∈ closure ((Subtype.val : S → E) '' (P : Set S))
    rw [himage, ← Submodule.topologicalClosure_coe, hspan]
    exact x.property
  let B : HilbertBasis I ℝ S := HilbertBasis.mk hv hsp
  refine ⟨I, B, μ, ?_⟩
  intro i
  have hBi : B i = v i := congrFun (HilbertBasis.coe_mk hv hsp) i
  rw [hBi]
  exact heigen i

end Schauder
