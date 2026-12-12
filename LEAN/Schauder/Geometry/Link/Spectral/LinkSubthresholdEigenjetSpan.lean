import Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

/-! # Finite-dimensional span of Jacobi modes below a fixed cutoff -/

namespace Schauder

open Filter InnerProductSpace Set TopologicalSpace
open scoped InnerProductSpace Topology

open private secondCountableTopology_linkJets
  from Schauder.Geometry.Link.Spectral.LinkSpectralCountability
open private finite_of_orthonormal_subthreshold_eigenjets
  from Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- All smooth Jacobi modes with eigenvalues bounded above by a given cutoff
have finite-dimensional span in the angular order-zero Hilbert space. -/
theorem finiteDimensional_span_subthreshold_eigenjets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (N : ℕ) :
    FiniteDimensional ℝ (Submodule.span ℝ
      {v : LinkJetL2 A 0 | ∃ μ : ℝ, μ ≤ (N : ℝ) ∧ v ∈ linkEigenJets A μ}) := by
  classical
  let E (μ : ℝ) : Submodule ℝ (LinkJetL2 A 0) :=
    { carrier := linkEigenJets A μ
      zero_mem' := zero_mem_linkEigenJets A hsphere μ
      add_mem' := by
        intro v w hv hw
        simpa only [one_smul] using linear_combination_mem_linkEigenJets A hsphere μ v w hv hw 1 1
      smul_mem' := by
        intro c v hv
        simpa only [smul_zero, add_zero] using linear_combination_mem_linkEigenJets A hsphere μ v 0
          hv (zero_mem_linkEigenJets A hsphere μ) c 0 }
  let S := {v : LinkJetL2 A 0 | ∃ μ : ℝ, μ ≤ (N : ℝ) ∧ v ∈ E μ}
  let _ := secondCountableTopology_linkJets (s := 0) A
  let _ : Nonempty S := ⟨⟨0, 0, Nat.cast_nonneg N, (E 0).zero_mem⟩⟩
  let u (j : ℕ) := (denseSeq S j).val
  choose μ hμ hu using fun j => (denseSeq S j).property
  have horth (a ν : ℝ) (hne : a ≠ ν) (v : LinkJetL2 A 0) (hv : v ∈ E a)
      (w : LinkJetL2 A 0) (hw : w ∈ E ν) : ⟪v, w⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_linkEigenJets A hsphere hne hv hw
  have hgs (j : ℕ) : gramSchmidt ℝ u j ∈ E (μ j) :=
    gramSchmidt_mem_orthogonal_submodule E horth μ u hu j
  let I : Set ℕ := {j | gramSchmidt ℝ u j ≠ 0}
  let b (j : I) : LinkJetL2 A 0 := gramSchmidtNormed ℝ u j.val
  have hb : Orthonormal ℝ b := by
    constructor
    · intro j
      change ‖gramSchmidtNormed ℝ u j.val‖ = 1
      rw [gramSchmidtNormed, norm_smul_inv_norm (𝕜 := ℝ)]
      exact j.property
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      change ⟪gramSchmidtNormed ℝ u i.val, gramSchmidtNormed ℝ u j.val⟫_ℝ = 0
      simp [gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
        gramSchmidt_orthogonal ℝ u hne]
  have hbEig (j : I) : b j ∈ E (μ j.val) :=
    (E (μ j.val)).smul_mem _ (hgs j.val)
  let _ : Finite I := finite_of_orthonormal_subthreshold_eigenjets A hsphere
    (k := N + 1) b (fun j => μ j.val) hb (fun j => by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        (show μ j.val ≤ (N : ℝ) ∧ b j ∈ linkEigenJets A (μ j.val) from ⟨hμ j.val, hbEig j⟩))
  let C := Submodule.span ℝ (range b)
  let _ : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (finite_range b)
  have hspan : C = Submodule.span ℝ (range u) := by
    calc
      _ = Submodule.span ℝ (range (gramSchmidtNormed ℝ u)) := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i.val, rfl⟩
        · apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          by_cases hj : gramSchmidt ℝ u j = 0
          · simp only [gramSchmidtNormed, hj, smul_zero]
            exact C.zero_mem
          · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      _ = _ := (span_gramSchmidtNormed_range u).trans (span_gramSchmidt ℝ u)
  have hCS : C = Submodule.span ℝ S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨j, hj⟩
      rw [← hj]
      exact Submodule.subset_span ⟨μ j.val, hμ j.val, hbEig j⟩
    · apply Submodule.span_le.mpr
      intro v hv
      have hC : IsClosed (C : Set (LinkJetL2 A 0)) := C.isClosed_of_finiteDimensional
      exact (denseRange_denseSeq S).induction_on (p := fun w : S => w.val ∈ C) ⟨v, hv⟩
        (hC.preimage continuous_subtype_val) (fun j => by
          change u j ∈ C
          rw [hspan]
          exact Submodule.subset_span (mem_range_self j))
  change FiniteDimensional ℝ (Submodule.span ℝ S)
  rw [← hCS]
  infer_instance

end Schauder
