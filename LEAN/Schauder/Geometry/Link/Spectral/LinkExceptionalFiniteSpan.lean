import Schauder.Geometry.Link.Spectral.LinkExceptionalRellich
import Schauder.Geometry.Link.Spectral.LinkExceptionalEnergy
import Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets
import Schauder.Geometry.Link.Spectral.LinkHighEigenfamily

/-! Finite span of the subthreshold eigenjets orthogonal to translations. -/

namespace Schauder

open Filter InnerProductSpace Set TopologicalSpace
open scoped InnerProductSpace Topology

open private secondCountableTopology_linkJets
  from Schauder.Geometry.Link.Spectral.LinkSpectralCountability

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem finite_of_orthonormal_subthreshold_eigenjets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ}
    {I : Type*} (b : I → LinkJetL2 A 0) (μ : I → ℝ)
    (hb : Orthonormal ℝ b)
    (heig : ∀ i, μ i ≤ (k : ℝ) - 1 ∧ b i ∈ linkEigenJets A (μ i)) :
    Finite I := by
  classical
  by_contra hinf
  let _ : Infinite I := not_finite_iff_infinite.mp hinf
  let e : ℕ ↪ I := Infinite.natEmbedding I
  let b₀ : ℕ → LinkJetL2 A 0 := b ∘ e
  have hb₀ : Orthonormal ℝ b₀ := hb.comp e e.injective
  obtain ⟨U, hEq, hRep⟩ := exists_smooth_eigenmode_representatives A hsphere b₀ (μ ∘ e)
    (fun j => (heig (e j)).2)
  let u (j : ℕ) := smoothLinkSobolev A hsphere 1 (U j)
  obtain ⟨R, _, hR⟩ := exists_uniform_orderOne_bound_finset_subthreshold_eigenmodes
    (l := l) hsphere k
  have hu (j : ℕ) : ‖u j‖ ≤ R := by
    have h := hR A {j} (fun _ => 1) (μ ∘ e) U b₀ hb₀ (fun i => (heig (e i)).1) hEq hRep
    simpa only [smoothLinkSobolev_finsetSmoothNormalSection, Finset.sum_singleton, one_smul,
      hb₀.norm_eq_one, mul_one, u] using h
  let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
  obtain ⟨S, hS, hcover⟩ :=
    (A.isCompactOperator_lowerLinkSobolevCLM_one_zero hsphere).image_closedBall_subset_compact R
  obtain ⟨z, _, φ, hφ, hlim⟩ := hS.tendsto_subseq fun n =>
    hcover ⟨u n, by simpa using hu n, rfl⟩
  have hv : ∀ j, (L (u j)).val = b₀ j := by
    intro j
    change (lowerLinkSobolevCLM A (Nat.zero_le 1) (smoothLinkSobolev A hsphere 1 (U j))).val = b₀ j
    rw [lowerLinkSobolevCLM_smoothLinkSobolev, hRep]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hlt : ‖b₀ (φ N) - b₀ (φ (N + 1))‖ < 1 := by
    have hLt := hN N le_rfl (N + 1) (Nat.le_succ N)
    change dist (L (u (φ N))).val (L (u (φ (N + 1)))).val < 1 at hLt
    simpa only [hv, dist_eq_norm] using hLt
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  have h := norm_sub_sq_real (b₀ (φ N)) (b₀ (φ (N + 1)))
  rw [hb₀.norm_eq_one, hb₀.norm_eq_one, hb₀.inner_eq_zero hne] at h
  nlinarith only [h, hlt, norm_nonneg (b₀ (φ N) - b₀ (φ (N + 1)))]

/-- The smooth subthreshold Jacobi modes orthogonal to translations have a
finite orthonormal spanning family, including the nontranslation zero modes. -/
theorem exists_orthonormal_span_subthreshold_eigenjets_orthogonal_translations
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    ∃ (q : ℕ) (b : Fin q → LinkJetL2 A 0) (μ : Fin q → ℝ),
      Orthonormal ℝ b ∧
      (∀ i, μ i < (k : ℝ) - 1 ∧ b i ∈ linkEigenJets A (μ i) ∧
        ∀ w ∈ linkTranslationJets A, ⟪b i, w⟫_ℝ = 0) ∧
      Submodule.span ℝ (range b) = Submodule.span ℝ
        {v | ∃ a : ℝ, a < (k : ℝ) - 1 ∧ v ∈ linkEigenJets A a ∧
          ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0} := by
  classical
  let TF : Submodule ℝ (LinkJetL2 A 0) := (Submodule.span ℝ (linkTranslationJets A))ᗮ
  have hTF (v : LinkJetL2 A 0) :
      v ∈ TF ↔ ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0 := by
    refine ⟨fun hv w hw => Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hw) hv,
      fun h => ?_⟩
    have hle : Submodule.span ℝ (linkTranslationJets A) ≤ (ℝ ∙ v)ᗮ :=
      Submodule.span_le.mpr fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h w hw)
    exact Submodule.orthogonal_le hle
      ((Submodule.le_orthogonal_orthogonal (ℝ ∙ v)) (Submodule.mem_span_singleton_self v))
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
  let F (μ : ℝ) : Submodule ℝ (LinkJetL2 A 0) := E μ ⊓ TF
  let S := {v : LinkJetL2 A 0 | ∃ μ : ℝ, μ < (k : ℝ) - 1 ∧ v ∈ F μ}
  let _ := secondCountableTopology_linkJets (s := 0) A
  let _ : Nonempty S := ⟨⟨0, (k : ℝ) - 1 - 1, sub_lt_self _ zero_lt_one, (F _).zero_mem⟩⟩
  let u (j : ℕ) := (denseSeq S j).val
  choose μ hμ hu using fun j => (denseSeq S j).property
  have horth (a ν : ℝ) (hne : a ≠ ν) (v : LinkJetL2 A 0) (hv : v ∈ F a)
      (w : LinkJetL2 A 0) (hw : w ∈ F ν) : ⟪v, w⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_linkEigenJets A hsphere hne hv.1 hw.1
  have hgs (j : ℕ) : gramSchmidt ℝ u j ∈ F (μ j) :=
    gramSchmidt_mem_orthogonal_submodule F horth μ u hu j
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
  have hbEig (j : I) : b j ∈ F (μ j.val) := by
    change gramSchmidtNormed ℝ u j.val ∈ F (μ j.val)
    unfold gramSchmidtNormed
    exact (F (μ j.val)).smul_mem _ (hgs j.val)
  let _ : Finite I := finite_of_orthonormal_subthreshold_eigenjets A hsphere b
    (fun j => μ j.val) hb (fun j => ⟨(hμ j.val).le, (hbEig j).1⟩)
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, b ∘ e, fun j => μ (e j).val, hb.comp e e.injective,
    fun j => ⟨hμ (e j).val, (hbEig (e j)).1, (hTF _).1 (hbEig (e j)).2⟩, ?_⟩
  have hfr : range (b ∘ e) = range b := e.surjective.range_comp b
  have hS : {v | ∃ a : ℝ, a < (k : ℝ) - 1 ∧ v ∈ linkEigenJets A a ∧
          ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0} = S := by
    ext v
    constructor
    · rintro ⟨a, ha, hEig, hT⟩
      exact ⟨a, ha, hEig, (hTF v).2 hT⟩
    · rintro ⟨a, ha, hEig, hT⟩
      exact ⟨a, ha, hEig, (hTF v).1 hT⟩
  rw [hfr, hS]
  have hspan : Submodule.span ℝ (range b) = Submodule.span ℝ (range u) := by
    calc
      _ = Submodule.span ℝ (range (gramSchmidtNormed ℝ u)) := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i.val, rfl⟩
        · apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          by_cases hj : gramSchmidt ℝ u j = 0
          · have hz : gramSchmidtNormed ℝ u j = 0 := by
              simp only [gramSchmidtNormed, hj, smul_zero]
            rw [hz]
            exact (Submodule.span ℝ (range b)).zero_mem
          · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      _ = _ := (span_gramSchmidtNormed_range u).trans (span_gramSchmidt ℝ u)
  let C := Submodule.span ℝ (range b)
  let _ : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (finite_range b)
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
        change u j ∈ Submodule.span ℝ (range b)
        rw [hspan]
        exact Submodule.subset_span (mem_range_self j))

end Schauder
