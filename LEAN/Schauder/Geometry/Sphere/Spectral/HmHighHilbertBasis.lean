import Schauder.Geometry.Sphere.Spectral.HmGapFourEigenjetValueDensity
import Schauder.Geometry.Sphere.Spectral.HmAngularGraphEigenvalueOrthogonality
import Schauder.Geometry.Link.Spectral.LinkSpectralCountability
import Schauder.Geometry.Link.Spectral.LinkModeGramSchmidt
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A complete orthonormal eigenbasis of the high tangent value space on the sphere. -/

namespace Schauder

open MeasureTheory InnerProductSpace TopologicalSpace
open scoped InnerProductSpace

open private Schauder.secondCountableTopology_linkJets from
  Schauder.Geometry.Link.Spectral.LinkSpectralCountability

noncomputable section

/-- The high tangent value jets admitting an order-two graph eigenvector. -/
def hmHighEigenjets (P : LinkAtlas 2 hmSphere) (μ : ℝ) : Set (HmSobolev P 0) :=
  {v | ∃ u : HmSobolev P 2, hmLowerJet P (Nat.zero_le 2) u.val = v.val ∧
    has_hm_angular_image P (s := 0) u (μ • v)}

private def hmHighToTangent (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    HmSobolev P s →ₗ[ℝ] ↥(hmTangentSobolevSubspace P s) :=
  Submodule.inclusion inf_le_left

/-- The chart graph at order zero is exactly the trace map on order-two jets. -/
theorem has_hm_angular_image_zero_iff_trace_eq
    (P : LinkAtlas 2 hmSphere)
    (T : ↥(hmTangentSobolevSubspace P 2) →L[ℝ] LinkJetL2 P 0)
    (hT : ∀ (u : ↥(hmTangentSobolevSubspace P 2)) (i : Fin P.count),
      ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (T u ⟨0, i, Fin.elim0⟩) p =
          -(∑ a : Fin 3, (hmJetComponent P u.val 2 (le_refl 2) i (fun _ => a)) p) -
            (hmJetComponent P u.val 0 (Nat.zero_le 2) i Fin.elim0) p)
    (u : HmSobolev P 2) (v : HmSobolev P 0) :
    has_hm_angular_image P (s := 0) u v ↔
      T (⟨u.val, u.property.1⟩ : ↥(hmTangentSobolevSubspace P 2)) = v.val := by
  rw [has_hm_angular_image_iff_ae_full_chart]
  let U := hmHighToTangent P 2 u
  change _ ↔ T U = v.val
  constructor
  · intro h
    apply PiLp.ext
    rintro ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    have ha : a = Fin.elim0 := funext fun k => Fin.elim0 k
    subst a
    apply Lp.ext
    filter_upwards [hT U i, h i] with p hp hq
    exact hp.trans hq.symm
  · intro h i
    filter_upwards [hT U i] with p hp
    rw [h] at hp
    exact hp

private theorem exists_hmHighEigenjetSubmodules_of_domain (P : LinkAtlas 2 hmSphere)
    (D : Submodule ℝ (LinkJetL2 P 2)) :
    ∃ S : ℝ → Submodule ℝ (HmSobolev P 0), ∀ μ,
      (S μ : Set (HmSobolev P 0)) = {v | ∃ u : HmSobolev P 2,
        hmLowerJet P (Nat.zero_le 2) u.val = v.val ∧
        has_hm_angular_image P (s := 0) u (μ • v) ∧ u.val ∈ D} := by
  obtain ⟨T, hT, _⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let J := T.toLinearMap.comp (hmHighToTangent P 2)
  have hJ (u : HmSobolev P 2) (v : HmSobolev P 0) :
      has_hm_angular_image P (s := 0) u v ↔ J u = v.val :=
    has_hm_angular_image_zero_iff_trace_eq P T hT u v
  refine ⟨fun μ =>
    { carrier := {v | ∃ u : HmSobolev P 2,
        hmLowerJet P (Nat.zero_le 2) u.val = v.val ∧
        has_hm_angular_image P (s := 0) u (μ • v) ∧ u.val ∈ D}
      zero_mem' := by
        refine ⟨0, map_zero _, (hJ 0 _).mpr ?_, D.zero_mem⟩
        rw [smul_zero, map_zero]
        rfl
      add_mem' := by
        intro x y hx hy
        obtain ⟨u, hu, huJ, huD⟩ := hx
        obtain ⟨w, hw, hwJ, hwD⟩ := hy
        refine ⟨u + w, ?_, (hJ _ _).mpr ?_, D.add_mem huD hwD⟩
        · rw [Submodule.coe_add, map_add, hu, hw, Submodule.coe_add]
        · rw [map_add, (hJ _ _).mp huJ, (hJ _ _).mp hwJ]
          simp only [Submodule.coe_smul, Submodule.coe_add, smul_add]
      smul_mem' := by
        intro c x hx
        obtain ⟨u, hu, huJ, huD⟩ := hx
        refine ⟨c • u, ?_, (hJ _ _).mpr ?_, D.smul_mem c huD⟩
        · rw [Submodule.coe_smul, map_smul, hu, Submodule.coe_smul]
        · rw [map_smul, (hJ _ _).mp huJ]
          simp only [Submodule.coe_smul, smul_comm c μ] }, fun _ => rfl⟩

private theorem exists_hmHighEigenjetSubmodules (P : LinkAtlas 2 hmSphere) :
    ∃ S : ℝ → Submodule ℝ (HmSobolev P 0), ∀ μ, (S μ : Set (HmSobolev P 0)) = hmHighEigenjets P μ := by
  obtain ⟨S, hS⟩ := exists_hmHighEigenjetSubmodules_of_domain P ⊤
  exact ⟨S, fun μ => by simpa only [Submodule.mem_top, and_true, hmHighEigenjets] using hS μ⟩

private theorem topologicalClosure_span_hmHigh_of_image (P : LinkAtlas 2 hmSphere)
    (B : Set (HmSobolev P 0))
    (hImageSpan : (Submodule.span ℝ
      ((Subtype.val : HmSobolev P 0 → LinkJetL2 P 0) '' B)).topologicalClosure =
        hmHighSobolevSubspace P 0) :
    (Submodule.span ℝ B).topologicalClosure = ⊤ := by
  let H := hmHighSobolevSubspace P 0
  apply top_unique
  intro v _
  change v ∈ closure (Submodule.span ℝ B : Set (HmSobolev P 0))
  have hEmbedding := (isClosed_hmHighSobolevSubspace P 0).isClosedEmbedding_subtypeVal.isEmbedding
  rw [hEmbedding.closure_eq_preimage_closure_image _]
  change v.val ∈ closure ((H.subtype : HmSobolev P 0 →ₗ[ℝ] LinkJetL2 P 0) ''
    (Submodule.span ℝ B : Set (HmSobolev P 0)))
  rw [← Submodule.map_coe, Submodule.map_span]
  change v.val ∈ closure (Submodule.span ℝ ((Subtype.val : HmSobolev P 0 → LinkJetL2 P 0) '' B) :
    Set (LinkJetL2 P 0))
  rw [← Submodule.topologicalClosure_coe, hImageSpan]
  exact v.property

private theorem topologicalClosure_span_hmHighEigenjets (P : LinkAtlas 2 hmSphere) :
    (Submodule.span ℝ {v : HmSobolev P 0 |
      ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ hmHighEigenjets P μ}).topologicalClosure = ⊤ := by
  let B := {v : HmSobolev P 0 | ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ hmHighEigenjets P μ}
  have hImage : (Subtype.val : HmSobolev P 0 → LinkJetL2 P 0) '' B =
      {v | ∃ (μ : ℝ) (u : HmSobolev P 2) (w : HmSobolev P 0),
        4 ≤ μ ∧ v = w.val ∧ hmLowerJet P (Nat.zero_le 2) u.val = w.val ∧
          has_hm_angular_image P (s := 0) u (μ • w)} := by
    ext v
    constructor
    · rintro ⟨w, ⟨μ, hμ, u, hu, hg⟩, rfl⟩
      exact ⟨μ, u, w, hμ, rfl, hu, hg⟩
    · rintro ⟨μ, u, w, hμ, rfl, hu, hg⟩
      exact ⟨w, ⟨μ, hμ, u, hu, hg⟩, rfl⟩
  apply topologicalClosure_span_hmHigh_of_image P B
  rw [hImage, P.closedSpan_hmGapFourEigenjetValues]

/-- A dense family of subspaces of the spherical eigenspaces has a complete
orthonormal eigenbasis preserving membership in those subspaces. -/
private theorem exists_hmHighHilbertBasis_of_submodules (P : LinkAtlas 2 hmSphere)
    (S : ℝ → Submodule ℝ (HmSobolev P 0))
    (hS : ∀ μ v, v ∈ S μ → v ∈ hmHighEigenjets P μ)
    (hSspan : (Submodule.span ℝ
      {v : HmSobolev P 0 | ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ S μ}).topologicalClosure = ⊤) :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
      ∀ i, 4 ≤ μ i ∧ b i ∈ S (μ i) := by
  classical
  let E := HmSobolev P 0
  let _ := Schauder.secondCountableTopology_linkJets (s := 0) P
  let _ : CompleteSpace E := (isClosed_hmHighSobolevSubspace P 0).completeSpace_coe
  let B : Set E := {v | ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ S μ}
  let _ : Nonempty B := ⟨⟨0, 4, le_rfl, (S 4).zero_mem⟩⟩
  let g := denseSeq B
  let u (i : ℕ) := (g i).val
  choose μ hμ hu using fun i => (g i).property
  have horth (a r : ℝ) (hne : a ≠ r) (v : E) (hv : v ∈ S a)
      (w : E) (hw : w ∈ S r) : ⟪v, w⟫_ℝ = 0 := by
    obtain ⟨V, hV, hgraphV⟩ := hS a v hv
    obtain ⟨W, hW, hgraphW⟩ := hS r w hw
    exact inner_hm_value_eq_zero_of_distinct_graph_eigenvalues P hne hV hW hgraphV hgraphW
  have hgs (i : ℕ) : gramSchmidt ℝ u i ∈ S (μ i) :=
    gramSchmidt_mem_orthogonal_submodule S horth μ u hu i
  let I : Set ℕ := {i | gramSchmidt ℝ u i ≠ 0}
  let b (i : I) : E := gramSchmidtNormed ℝ u i.val
  have hb : Orthonormal ℝ b := by
    constructor
    · intro i
      change ‖gramSchmidtNormed ℝ u i.val‖ = 1
      rw [gramSchmidtNormed, norm_smul_inv_norm (𝕜 := ℝ)]
      exact i.property
    · intro i j hij
      have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      change ⟪gramSchmidtNormed ℝ u i.val, gramSchmidtNormed ℝ u j.val⟫_ℝ = 0
      simp [gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
        gramSchmidt_orthogonal ℝ u hij']
  have hspan : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range u) := by
    rw [← span_gramSchmidt ℝ u, ← span_gramSchmidtNormed_range u]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.val, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : gramSchmidt ℝ u i = 0
      · simp only [gramSchmidtNormed, hi, smul_zero]
        exact (Submodule.span ℝ (Set.range b)).zero_mem
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range b)).topologicalClosure := by
    rw [hspan, ← hSspan]
    apply Submodule.topologicalClosure_minimal _ _ isClosed_closure
    apply Submodule.span_le.mpr
    intro v hv
    exact (denseRange_denseSeq B).induction_on
      (p := fun w : B => w.val ∈ (Submodule.span ℝ (Set.range u)).topologicalClosure) ⟨v, hv⟩
      (isClosed_closure.preimage continuous_subtype_val) (fun i =>
        Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
  let H := HilbertBasis.mk hb hsp
  refine ⟨I, H, fun i => μ i.val, fun i => ⟨hμ i.val, ?_⟩⟩
  rw [show H i = b i from congrFun (HilbertBasis.coe_mk hb hsp) i]
  exact (S (μ i.val)).smul_mem _ (hgs i.val)

/-- The genuine high order-zero tangent space has a complete orthonormal
basis of graph eigenjets with shifted angular eigenvalue at least four. -/
theorem LinkAtlas.exists_hmHighHilbertBasis (P : LinkAtlas 2 hmSphere) :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
      ∀ i, 4 ≤ μ i ∧ b i ∈ hmHighEigenjets P (μ i) := by
  obtain ⟨S, hS⟩ := exists_hmHighEigenjetSubmodules P
  have hsub (μ : ℝ) (v : HmSobolev P 0) (hv : v ∈ S μ) : v ∈ hmHighEigenjets P μ := by
    change v ∈ (S μ : Set (HmSobolev P 0)) at hv
    simpa only [hS] using hv
  have hspan : (Submodule.span ℝ
      {v : HmSobolev P 0 | ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ S μ}).topologicalClosure = ⊤ := by
    simpa only [← SetLike.mem_coe, hS] using topologicalClosure_span_hmHighEigenjets P
  obtain ⟨I, b, μ, hb⟩ := exists_hmHighHilbertBasis_of_submodules P S hsub hspan
  exact ⟨I, b, μ, fun i => ⟨(hb i).1, hsub _ _ (hb i).2⟩⟩

end

end Schauder
