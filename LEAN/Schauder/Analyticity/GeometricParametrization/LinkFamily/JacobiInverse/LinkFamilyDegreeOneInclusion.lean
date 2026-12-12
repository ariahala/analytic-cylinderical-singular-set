import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! The degree-one kernel and its angular L² complement at each Sobolev order. -/

namespace Schauder.Analyticity

variable {l d : ℕ} {Γ : Set (Vec d)}

private noncomputable def linkOrderZeroCLM (A : LinkAtlas l Γ) (s : ℕ) :
    LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
  (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))

private theorem linkOrderZeroCLM_apply (A : LinkAtlas l Γ) (s : ℕ) (u : LinkSobolev A s) :
    linkOrderZeroCLM A s u = lowerLinkJet A (Nat.zero_le s) u :=
  lowerLinkSobolevCLM_val A (Nat.zero_le s) u

private theorem linkOrderZeroCLM_injective (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    Function.Injective (linkOrderZeroCLM A s) := by
  intro u v huv
  exact lowerLinkSobolevCLM_injective A hsphere (Nat.zero_le s) (Subtype.ext huv)

private theorem existsUnique_degreeOneSobolevLift (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    ∃! u : LinkSobolev A s, linkOrderZeroCLM A s u = b.val := by
  have hb : b.val ∈ linkEigenJets A ((k : ℝ) - 1) :=
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k ▸ b.property
  obtain ⟨v, _, hjet⟩ := hb
  have hv : linkOrderZeroCLM A s (smoothLinkSobolev A hsphere s v) = b.val := by
    rw [linkOrderZeroCLM_apply, lowerLinkJet_smoothLinkSobolev]
    exact smoothLinkSobolev_eq_of_ae A hsphere v hjet
  exact ⟨smoothLinkSobolev A hsphere s v, hv,
    fun _ hu => linkOrderZeroCLM_injective A hsphere s (hu.trans hv.symm)⟩

private noncomputable def degreeOneSobolevLift (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    LinkSobolev A s :=
  Classical.choose (existsUnique_degreeOneSobolevLift A hsphere k s b).exists

private theorem linkOrderZeroCLM_degreeOneSobolevLift (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    linkOrderZeroCLM A s (degreeOneSobolevLift A hsphere k s b) = b.val :=
  Classical.choose_spec (existsUnique_degreeOneSobolevLift A hsphere k s b).exists

/-- The inclusion of the angular L² degree-one space into each Sobolev space.
Smooth Jacobi fields give the lift, and restriction to order zero determines it. -/
noncomputable def linkDegreeOneSobolevInclusion (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) :
    ↥(linkDegreeOneSubspace A k) →L[ℝ] LinkSobolev A s := by
  let _ := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let L : ↥(linkDegreeOneSubspace A k) →ₗ[ℝ] LinkSobolev A s :=
    { toFun := degreeOneSobolevLift A hsphere k s
      map_add' := fun b c => by
        apply linkOrderZeroCLM_injective A hsphere s
        rw [map_add, linkOrderZeroCLM_degreeOneSobolevLift,
          linkOrderZeroCLM_degreeOneSobolevLift, linkOrderZeroCLM_degreeOneSobolevLift]
        rfl
      map_smul' := fun a b => by
        apply linkOrderZeroCLM_injective A hsphere s
        rw [map_smul, linkOrderZeroCLM_degreeOneSobolevLift,
          linkOrderZeroCLM_degreeOneSobolevLift]
        rfl }
  exact ⟨L, L.continuous_of_finiteDimensional⟩

theorem lowerLinkJet_linkDegreeOneSobolevInclusion (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    lowerLinkJet A (Nat.zero_le s) (linkDegreeOneSobolevInclusion A hsphere k s b) = b.val := by
  rw [← linkOrderZeroCLM_apply]
  exact linkOrderZeroCLM_degreeOneSobolevLift A hsphere k s b

/-- Project the order-zero jet orthogonally onto the actual Jacobi eigenspace. -/
noncomputable def linkDegreeOneSobolevProjection (A : LinkAtlas l Γ) (k s : ℕ) :
    LinkSobolev A s →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
  (linkDegreeOneSubspace A k).orthogonalProjectionOnto.comp (linkOrderZeroCLM A s)

theorem linkDegreeOneSobolevProjection_inclusion (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    linkDegreeOneSobolevProjection A k s (linkDegreeOneSobolevInclusion A hsphere k s b) = b := by
  change (linkDegreeOneSubspace A k).orthogonalProjectionOnto (linkOrderZeroCLM A s _) = b
  rw [linkOrderZeroCLM_apply, lowerLinkJet_linkDegreeOneSobolevInclusion,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem normalizedLinkParameter_iff_sobolevProjection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) (v : SmoothNormalSection A)
    (b : ↥(linkDegreeOneSubspace A k)) :
    normalizedLinkParameter A k v b ↔
      linkDegreeOneSobolevProjection A k s (smoothLinkSobolev A hsphere s v) = b := by
  rw [normalizedLinkParameter_iff_projection hsphere]
  change _ ↔ (linkDegreeOneSubspace A k).orthogonalProjectionOnto (linkOrderZeroCLM A s _) = b
  rw [linkOrderZeroCLM_apply, lowerLinkJet_smoothLinkSobolev]

end Schauder.Analyticity
