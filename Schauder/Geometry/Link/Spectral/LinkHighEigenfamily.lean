import Schauder.Geometry.Link.Spectral.LinkSpectralCountability
import Schauder.Geometry.Link.Spectral.LinkEigenJetLinear
import Schauder.Geometry.Link.Jacobi.LinkJacobiEigenOrthogonality
import Schauder.Geometry.Link.Spectral.LinkModeGramSchmidt

namespace Schauder

open InnerProductSpace
open scoped InnerProductSpace

/-- The superlinear block is the closed span of an orthonormal family of
smooth Jacobi eigenjets with eigenvalues strictly above `k - 1`. -/
theorem exists_orthonormal_superlinear_eigenjet_family {l d k : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {γ : ℝ} (hγ : is_spectral_exponent A k γ) :
    ∃ (I : Set ℕ) (b : I → LinkJetL2 A 0) (μ : I → ℝ),
      Orthonormal ℝ b ∧
      (∀ i, (k : ℝ) - 1 < μ i ∧ b i ∈ linkEigenJets A (μ i)) ∧
      (Submodule.span ℝ (Set.range b)).topologicalClosure = superlinearSubspace A k := by
  obtain ⟨μ, u, hu, hclosure⟩ := exists_dense_superlinear_eigenjet_sequence A hγ
  let S (a : ℝ) : Submodule ℝ (LinkJetL2 A 0) :=
    { carrier := linkEigenJets A a
      zero_mem' := zero_mem_linkEigenJets A hsphere a
      add_mem' := by
        intro v w hv hw
        change v + w ∈ linkEigenJets A a
        simpa only [one_smul] using
          linear_combination_mem_linkEigenJets A hsphere a v w hv hw 1 1
      smul_mem' := by
        intro c v hv
        change c • v ∈ linkEigenJets A a
        simpa only [smul_zero, add_zero] using
          linear_combination_mem_linkEigenJets A hsphere a v 0 hv
            (zero_mem_linkEigenJets A hsphere a) c 0 }
  have horth (a ν : ℝ) (hne : a ≠ ν)
      (v : LinkJetL2 A 0) (hv : v ∈ S a)
      (w : LinkJetL2 A 0) (hw : w ∈ S ν) : ⟪v, w⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_linkEigenJets A hsphere hne hv hw
  have huS (i : ℕ) : u i ∈ S (μ i) := (hu i).2
  have hgs (i : ℕ) : gramSchmidt ℝ u i ∈ S (μ i) :=
    gramSchmidt_mem_orthogonal_submodule S horth μ u huS i

  let I : Set ℕ := {i | gramSchmidt ℝ u i ≠ 0}
  let b (i : I) : LinkJetL2 A 0 := gramSchmidtNormed ℝ u i.val
  refine ⟨I, b, fun i => μ i.val, ?_, ?_, ?_⟩
  · constructor
    · intro i
      have hi : gramSchmidt ℝ u i.val ≠ 0 := i.property
      change ‖gramSchmidtNormed ℝ u i.val‖ = 1
      rw [gramSchmidtNormed, norm_smul_inv_norm (𝕜 := ℝ)]
      exact hi
    · intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      change ⟪gramSchmidtNormed ℝ u i.val, gramSchmidtNormed ℝ u j.val⟫_ℝ = 0
      simp [gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
        gramSchmidt_orthogonal ℝ u hij']
  · intro i
    refine ⟨(hu i.val).1, ?_⟩
    change gramSchmidtNormed ℝ u i.val ∈ S (μ i.val)
    unfold gramSchmidtNormed
    exact (S (μ i.val)).smul_mem _ (hgs i.val)
  · have hspan :
        Submodule.span ℝ (Set.range b) =
          Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ u)) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i.val, rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        by_cases hi : gramSchmidt ℝ u i = 0
        · have hz : gramSchmidtNormed ℝ u i = 0 := by
            simp only [gramSchmidtNormed, hi, smul_zero]
          rw [hz]
          exact (Submodule.span ℝ (Set.range b)).zero_mem
        · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [hspan, span_gramSchmidtNormed_range u, span_gramSchmidt ℝ u]
    exact hclosure

end Schauder
