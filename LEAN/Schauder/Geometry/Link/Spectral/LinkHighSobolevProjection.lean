import Schauder.Geometry.Link.Spectral.LinkHighSobolevCompletion
import Schauder.Geometry.Link.Spectral.LinkHighSobolevClosed
import Schauder.Geometry.Link.Spectral.LinkHighSobolevLowerOrder
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-! Projection onto the high geometric Sobolev block and its derivatives. -/

namespace Schauder

open Filter Set
open scoped ContDiff Topology

open private traceLift_dirDeriv_comp_clm traceLift_dirDeriv_dirDeriv_comp_clm
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {l d n : ℕ} {Γ : Set (Vec d)}

private theorem isClosed_linkHighSobolevSubspace (A : LinkAtlas l Γ) (k s : ℕ) :
    IsClosed (linkHighSobolevSubspace A k s : Set (LinkSobolev A s)) := by
  convert isClosed_setOf_is_superlinear_section (k := k) (s := s) A using 1
  ext u
  exact mem_linkHighSobolevSubspace_iff A u

private theorem completeSpace_linkHighSobolevSubspace (A : LinkAtlas l Γ) (k s : ℕ) :
    CompleteSpace ↥(linkHighSobolevSubspace A k s) := by
  let _ : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  exact (isClosed_linkHighSobolevSubspace A k s).completeSpace_coe

/-- The orthogonal projection onto the completed high Sobolev space. -/
noncomputable def linkHighSobolevProjection (A : LinkAtlas l Γ) (k s : ℕ) :
    LinkSobolev A s →L[ℝ] ↥(linkHighSobolevSubspace A k s) := by
  letI := completeSpace_linkHighSobolevSubspace A k s
  exact (linkHighSobolevSubspace A k s).orthogonalProjectionOnto

theorem norm_linkHighSobolevProjection_le (A : LinkAtlas l Γ) (k s : ℕ) :
    ‖linkHighSobolevProjection A k s‖ ≤ 1 := by
  let _ := completeSpace_linkHighSobolevSubspace A k s
  exact (linkHighSobolevSubspace A k s).orthogonalProjectionOnto_norm_le

theorem linkHighSobolevProjection_val_of_high (A : LinkAtlas l Γ) {k s : ℕ}
    {u : LinkSobolev A s} (hu : is_superlinear_section A k u) :
    (linkHighSobolevProjection A k s u).val = u := by
  let _ := completeSpace_linkHighSobolevSubspace A k s
  let v : ↥(linkHighSobolevSubspace A k s) := ⟨u, (mem_linkHighSobolevSubspace_iff A u).2 hu⟩
  exact congrArg Subtype.val ((linkHighSobolevSubspace A k s).orthogonalProjectionOnto_mem_subspace_eq_self v)

/-- Forgetting derivatives preserves the high block. -/
noncomputable def lowerLinkHighSobolevCLM (A : LinkAtlas l Γ) (k : ℕ) {r s : ℕ} (h : r ≤ s) :
    ↥(linkHighSobolevSubspace A k s) →L[ℝ] ↥(linkHighSobolevSubspace A k r) :=
  ((lowerLinkSobolevCLM A h).comp (linkHighSobolevSubspace A k s).subtypeL).codRestrict
    (linkHighSobolevSubspace A k r) fun u => (mem_linkHighSobolevSubspace_iff A _).2
      ((is_superlinear_section_lowerLinkSobolevCLM_iff A k h u.val).2
        ((mem_linkHighSobolevSubspace_iff A u.val).1 u.property))

theorem lowerLinkHighSobolevCLM_val (A : LinkAtlas l Γ) (k : ℕ) {r s : ℕ} (h : r ≤ s)
    (u : ↥(linkHighSobolevSubspace A k s)) :
    (lowerLinkHighSobolevCLM A k h u).val = lowerLinkSobolevCLM A h u.val := rfl

private theorem dirDeriv_eqOn_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point n)} {q z : Point n → E} (hU : IsOpen U) (h : EqOn q z U) (v : Point n) :
    EqOn (dirDeriv v q) (dirDeriv v z) U := by
  intro p hp
  have hnear : ∀ᶠ x in nhds p, x ∈ U := hU.mem_nhds hp
  have heq : q =ᶠ[nhds p] z := hnear.mono fun _ hx => h hx
  simp only [dirDeriv, heq.fderiv_eq]

private theorem dirDeriv_comp_clm_eqOn {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) (J : F →L[ℝ] E) {U : Set (Point n)} (hU : IsOpen U)
    {q : Point n → E} (hfix : EqOn (J ∘ P ∘ q) q U) (hqd : ContDiffOn ℝ 2 q U)
    {p : Point n} (hp : p ∈ U) :
    (∀ v, J (dirDeriv v (P ∘ q) p) = dirDeriv v q p) ∧
      (∀ v w, J (dirDeriv v (dirDeriv w (P ∘ q)) p) = dirDeriv v (dirDeriv w q) p) := by
  have hz : ContDiffAt ℝ 2 (P ∘ q) p := (P.contDiff.comp_contDiffOn hqd).contDiffAt (hU.mem_nhds hp)
  exact ⟨fun v => (traceLift_dirDeriv_comp_clm J v (hz.differentiableAt (by norm_num))).symm.trans
    (dirDeriv_eqOn_of_eqOn hU hfix v hp),
    fun v w => (traceLift_dirDeriv_dirDeriv_comp_clm J v w hz).symm.trans
      (dirDeriv_eqOn_of_eqOn hU (dirDeriv_eqOn_of_eqOn hU hfix w) v hp)⟩

/-- On an open set where the sections are high, taking base derivatives after
projecting into the high subtype yields the original derivatives. -/
theorem dirDeriv_linkHighSobolevProjection_val (A : LinkAtlas l Γ) {k s : ℕ}
    {U : Set (Point n)} (hU : IsOpen U) {q : Point n → LinkSobolev A s}
    (hq : ∀ p ∈ U, is_superlinear_section A k (q p)) (hqd : ContDiffOn ℝ 2 q U)
    {p : Point n} (hp : p ∈ U) :
    let z := linkHighSobolevProjection A k s ∘ q
    (∀ v, (dirDeriv v z p).val = dirDeriv v q p) ∧
      (∀ v w, (dirDeriv v (dirDeriv w z) p).val = dirDeriv v (dirDeriv w q) p) := by
  exact @dirDeriv_comp_clm_eqOn n (LinkSobolev A s) ↥(linkHighSobolevSubspace A k s)
    inferInstance (Submodule.normedSpace (linkSobolevSubspace A s))
    inferInstance (instNormedSpaceLinkHighSobolevSubspace A)
    (linkHighSobolevProjection A k s) (linkHighSobolevSubspace A k s).subtypeL U hU q
    (fun x hx => linkHighSobolevProjection_val_of_high A (hq x hx)) hqd p hp

/-- The base differential part commutes with projection into the high subtype
on the open set on which the original section is high. -/
theorem normalizedSuperlinearBase_linkHighSobolevProjection_val (A : LinkAtlas l Γ) {k s : ℕ}
    (radialDim : ℕ) {U : Set (Point n)} (hU : IsOpen U) {q : Point n → LinkSobolev A s}
    (hq : ∀ p ∈ U, is_superlinear_section A k (q p)) (hqd : ContDiffOn ℝ 2 q U)
    {p : Point n} (hp : p ∈ U) :
    (normalizedSuperlinearBase radialDim (linkHighSobolevProjection A k s ∘ q) p).val =
      normalizedSuperlinearBase radialDim q p := by
  obtain ⟨h₁, h₂⟩ := dirDeriv_linkHighSobolevProjection_val A hU hq hqd hp
  let J := (linkHighSobolevSubspace A k s).subtypeL
  change J (normalizedSuperlinearBase radialDim (linkHighSobolevProjection A k s ∘ q) p) = _
  simp only [normalizedSuperlinearBase, map_add, map_smul, map_sum, J, Submodule.subtypeL_apply, h₁, h₂]

end Schauder
