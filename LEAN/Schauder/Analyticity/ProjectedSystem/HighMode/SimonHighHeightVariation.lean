import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialHighProjection
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariationVelocity

/-! # Admissible complementary height variations and their physical velocity -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The high angular constraint is precisely the simultaneous vanishing of
the translation and degree-one moments, also for nonsmooth L² inputs. -/
theorem unitAnnulusGaugeMoments_eq_zero_iff_high (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (u : LinkJetL2 A 0) :
    unitAnnulusGaugeMoments A hsphere k u = 0 ↔ linkHighProjection A k u = u := by
  refine ⟨linkHighProjection_eq_self_of_gaugeMoments_zero A hsphere k u,?_⟩
  intro h
  let T := unitAnnulusTranslationMomentSubspace A hsphere
  let B := linkDegreeOneSubspace A k
  let S := (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ)-1))).topologicalClosure
  let _ : CompleteSpace T := FiniteDimensional.completeSpace ℝ _
  let _ : CompleteSpace S := (show IsClosed (S : Set (LinkJetL2 A 0)) from isClosed_closure).completeSpace_coe
  change u - (S.orthogonalProjectionOnto u).val = u at h
  have hS : u ∈ Sᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext (sub_eq_self.mp h))
  have hT : T ≤ S := by
    intro w hw
    have hw' : w ∈ linkTranslationJets A := by rwa [linkTranslationJets_eq_range A hsphere]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hw'))
  have hB : B ≤ S := by
    intro w hw
    have hw' : w ∈ linkEigenJets A ((k : ℝ)-1) := by rwa [← coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr hw'))
  exact Prod.ext (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.orthogonal_le hT hS))
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.orthogonal_le hB hS))

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- A complementary normal test preserves the full moment and normal-fiber
conditions along the actual affine height path at every time. -/
theorem variedDividedHeight_normalized (p : SimonAnnularCenter n τ) (η : C(Γ,Vec d))
    (hη : ∀ θ, η θ ∈ sphericalNormalFiber Γ θ)
    (hhigh : linkHighProjection A k (linkContinuousJetL A η) = linkContinuousJetL A η) (t : ℝ) :
    let Q := p.val.1⁻¹ • (P.height p.val + t • η)
    (∀ θ, Q θ ∈ sphericalNormalFiber Γ θ) ∧ unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A Q) = 0 ∧
      linkHighProjection A k (linkContinuousJetL A Q) = linkContinuousJetL A Q := by
  intro Q
  have hQ : Q = P.dividedHeight p.val + (p.val.1⁻¹ * t) • η := by
    apply ContinuousMap.ext
    intro θ
    simp only [Q,dividedHeight,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_add,smul_smul]
  obtain ⟨hn,hm⟩ := P.dividedHeight_normalized p
  have hmη := (unitAnnulusGaugeMoments_eq_zero_iff_high A hsphere k _).mpr hhigh
  have hzero : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A Q) = 0 := by
    rw [hQ,map_add,map_smul,map_add,map_smul,hm,hmη,smul_zero,add_zero]
  refine ⟨fun θ => ?_,hzero,(unitAnnulusGaugeMoments_eq_zero_iff_high A hsphere k _).mp hzero⟩
  rw [hQ]
  exact (sphericalNormalFiber Γ θ).add_mem (hn θ) ((sphericalNormalFiber Γ θ).smul_mem _ (hη θ))

/-- The linear map taking an undivided height test to its true ambient
velocity, including the polar transport to the moving link. -/
noncomputable def heightVariationTransport (p : Point n) (θ : Γ) : Vec d →L[ℝ] Vec (d+n) :=
  ((splitCoords d n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))).comp
    (linkPolarNormalTransportAt (v (P.gauge p).2) θ)

theorem tripleVariationVelocity_height (η : Point n → C(Γ,Vec d)) (p : Point n) (θ : Γ) :
    P.tripleVariationVelocity η 0 p θ = P.heightVariationTransport p θ (η p θ) := by
  simp [tripleVariationVelocity,heightVariationTransport]

/-- The height-only path is affine in the ambient position for every time,
although the polar transport can vary in all spatial directions. -/
theorem tripleVariationPath_height (η : Point n → C(Γ,Vec d)) (t : ℝ) (p : Point n) (θ : Γ) :
    P.tripleVariationPath η 0 t p θ =
      P.tripleVariationPath η 0 0 p θ + t • P.heightVariationTransport p θ (η p θ) := by
  apply (splitCoords d n).injective
  simp [tripleVariationPath,heightVariationTransport,simonSlicePoint,ContinuousMap.smul_apply,add_assoc]
  constructor
  · ext i
    simp [add_assoc]
  · exact Or.inr rfl

end SimonPhysicalSlice
end Schauder.Analyticity
