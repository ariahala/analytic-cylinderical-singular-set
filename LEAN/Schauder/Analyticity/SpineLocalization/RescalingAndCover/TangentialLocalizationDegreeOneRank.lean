import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Spectral.LinkExceptionalBasisTransport

/-!
# An atlas-independent dimension bound for the degree-one carrier
-/

namespace Schauder.Analyticity

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Recharting smooth eigenfields preserves the dimension of the degree-one
space. The reference atlas can be fixed before choosing the data atlas. -/
theorem finrank_linkDegreeOneSubspace_le_of_atlas (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    Module.finrank ℝ (linkDegreeOneSubspace A k) ≤ Module.finrank ℝ (linkDegreeOneSubspace B k) := by
  classical
  letI : FiniteDimensional ℝ (linkDegreeOneSubspace A k) :=
    finiteDimensional_linkDegreeOneSubspace A hsphere k
  letI : FiniteDimensional ℝ (linkDegreeOneSubspace B k) :=
    finiteDimensional_linkDegreeOneSubspace B hsphere k
  let b := stdOrthonormalBasis ℝ (linkDegreeOneSubspace A k)
  let I := Fin (Module.finrank ℝ (linkDegreeOneSubspace A k))
  have hEigen (i : I) : (b i).val ∈ linkEigenJets A ((k : ℝ) - 1) :=
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k ▸ (b i).property
  choose u hu hrep using hEigen
  have huA (i : I) : (smoothLinkSobolev A hsphere 0 (u i)).val = (b i).val :=
    smoothLinkSobolev_eq_of_ae A hsphere (u i) (hrep i)
  let v (i : I) : linkDegreeOneSubspace B k := ⟨
    (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B (u i))).val, by
      rw [← SetLike.mem_coe, coe_linkDegreeOneSubspace_eq_linkEigenJets B hsphere k]
      exact ⟨_, A.satisfies_link_eigen_equation_rechart B hsphere (hu i), ae_smoothLinkSobolev B hsphere _⟩⟩
  have hInner (i j : I) : ⟪v i, v j⟫_ℝ = ⟪b i, b j⟫_ℝ := by
    change ⟪(smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B (u i))).val,
      (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B (u j))).val⟫_ℝ =
      ⟪(b i).val, (b j).val⟫_ℝ
    rw [← A.inner_smoothLinkSobolev_zero_rechart B hsphere, huA, huA]
  have hO : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hInner]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  simpa only [I, Fintype.card_fin] using hO.linearIndependent.fintype_card_le_finrank

end Schauder.Analyticity
