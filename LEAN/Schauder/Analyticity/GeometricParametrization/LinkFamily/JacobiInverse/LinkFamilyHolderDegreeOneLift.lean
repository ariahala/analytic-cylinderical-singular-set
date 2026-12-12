import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOneInclusion
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight
import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothEigenmodes

/-!
# Degree-one Jacobi fields in the global Hölder height space

The finite-dimensional angular degree-one space has a bounded linear inclusion into the
compatible chart heights. Each image is the Hölder encoding of a smooth Jacobi eigenfield.
-/

namespace Schauder.Analyticity

open Set TauCeti
open scoped NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private def degreeOneBasis (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ ↥(linkDegreeOneSubspace A k))) ℝ
      ↥(linkDegreeOneSubspace A k) :=
  letI : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) :=
    finiteDimensional_linkDegreeOneSubspace A hsphere k
  letI : Module.Free ℝ ↥(linkDegreeOneSubspace A k) := Module.Free.of_divisionRing ℝ _
  Module.finBasis ℝ ↥(linkDegreeOneSubspace A k)

private def degreeOneBasisField (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (i : Fin (Module.finrank ℝ ↥(linkDegreeOneSubspace A k))) : SmoothNormalSection A :=
  Classical.choose (exists_normalizedLinkEigenfield hsphere (degreeOneBasis hsphere k i))

private theorem degreeOneBasisField_spec (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (i : Fin (Module.finrank ℝ ↥(linkDegreeOneSubspace A k))) :
    satisfies_link_eigen_equation A ((k : ℝ) - 1) (degreeOneBasisField hsphere k i) ∧
      normalizedLinkParameter A k (degreeOneBasisField hsphere k i) (degreeOneBasis hsphere k i) :=
  Classical.choose_spec (exists_normalizedLinkEigenfield hsphere (degreeOneBasis hsphere k i))

/-- Realize the normalized degree-one parameter as a `C^{2,α}` normal height by extending
the smooth representatives of a finite basis linearly. -/
def linkDegreeOneHolderInclusion (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1) :
    ↥(linkDegreeOneSubspace A k) →L[ℝ] linkNormalHolderHeightSpace C α :=
  (degreeOneBasis hsphere k).constrL (fun i => smoothLinkHolderHeight C hα
    (degreeOneBasisField hsphere k i))

private theorem smoothLinkHolderHeight_finsetSmoothNormalSection {I : Type*}
    (C : AnnularChartCover A) (hα : α ≤ 1) (s : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) :
    smoothLinkHolderHeight C hα (finsetSmoothNormalSection A s c U) =
      ∑ i ∈ s, c i • smoothLinkHolderHeight C hα (U i) := by
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  let eval : linkNormalHolderHeightSpace C α →ₗ[ℝ] Vec d :=
    { toFun := fun V => V.val j p
      map_add' := fun V W => by
        change (V.val j + W.val j) p = _
        rw [CkHolderSpaceOn.coe_add, Pi.add_apply]
      map_smul' := fun a V => by
        change (a • V.val j) p = _
        rw [CkHolderSpaceOn.coe_smul, Pi.smul_apply]
        rfl }
  change (smoothLinkHolderHeight C hα (finsetSmoothNormalSection A s c U)).val j p =
    eval (∑ i ∈ s, c i • smoothLinkHolderHeight C hα (U i))
  calc
    _ = ((finsetSmoothNormalSection A s c U).val (A.param (C.index j) p)).val :=
      smoothLinkHolderHeight_apply C hα _ j p
    _ = ∑ i ∈ s, c i • ((U i).val (A.param (C.index j) p)).val :=
      finsetSmoothNormalSection_apply A s c U _
    _ = ∑ i ∈ s, eval (c i • smoothLinkHolderHeight C hα (U i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ((eval.map_smul (c i) (smoothLinkHolderHeight C hα (U i))).trans
        (congrArg (c i • ·) (smoothLinkHolderHeight_apply C hα (U i) j p))).symm
    _ = eval (∑ i ∈ s, c i • smoothLinkHolderHeight C hα (U i)) :=
      (map_sum eval (fun i => c i • smoothLinkHolderHeight C hα (U i)) s).symm

/-- Every height in the image of the inclusion is the encoding of a smooth degree-one
Jacobi field with the prescribed normalized parameter. -/
theorem linkDegreeOneHolderInclusion_exists_smooth (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1)
    (b : ↥(linkDegreeOneSubspace A k)) :
    ∃ v : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ) - 1) v ∧
      normalizedLinkParameter A k v b ∧
      smoothLinkHolderHeight C hα v = linkDegreeOneHolderInclusion C hsphere k hα b := by
  let B := degreeOneBasis (A := A) hsphere k
  let U := degreeOneBasisField (A := A) hsphere k
  let c := B.equivFun b
  let v := finsetSmoothNormalSection A Finset.univ c U
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j p
    rw [linkJacobiAt_finsetSmoothNormalSection A hsphere, finsetSmoothNormalSection_apply,
      ← Finset.sum_neg_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_neg, (degreeOneBasisField_spec hsphere k i).1 j p, smul_comm (c i)]
  · rw [normalizedLinkParameter_iff_sobolevProjection A hsphere k 0,
      smoothLinkSobolev_finsetSmoothNormalSection, map_sum]
    have hU (i : Fin (Module.finrank ℝ ↥(linkDegreeOneSubspace A k))) :
        linkDegreeOneSobolevProjection A k 0 (smoothLinkSobolev A hsphere 0 (U i)) = B i :=
      (normalizedLinkParameter_iff_sobolevProjection A hsphere k 0 (U i) (B i)).mp
        (degreeOneBasisField_spec hsphere k i).2
    simpa only [map_smul, hU] using B.sum_equivFun b
  · rw [linkDegreeOneHolderInclusion, Module.Basis.constrL_apply]
    exact smoothLinkHolderHeight_finsetSmoothNormalSection C hα Finset.univ c U

/-- A bounded projection that realizes the normalized parameter of smooth sections is a
left inverse of the degree-one Hölder inclusion. -/
theorem linkDegreeOneHolderProjection_inclusion (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1)
    (P : linkNormalHolderHeightSpace C α →L[ℝ] ↥(linkDegreeOneSubspace A k))
    (hP : ∀ (v : SmoothNormalSection A) (b : ↥(linkDegreeOneSubspace A k)),
      normalizedLinkParameter A k v b → P (smoothLinkHolderHeight C hα v) = b)
    (b : ↥(linkDegreeOneSubspace A k)) :
    P (linkDegreeOneHolderInclusion C hsphere k hα b) = b := by
  obtain ⟨v, _, hv, heq⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
  rw [← heq]
  exact hP v b hv

end

end Schauder.Analyticity
