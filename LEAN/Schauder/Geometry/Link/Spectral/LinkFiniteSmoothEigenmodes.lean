import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization
import Schauder.Geometry.Link.Spectral.LinkSpectrum
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear

/-! Finite combinations of smooth eigenmodes and the shifted Jacobi action. -/

namespace Schauder

open scoped ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {I : Type*}

/-- Finite linear combinations in the smooth normal core. -/
noncomputable def finsetSmoothNormalSection (A : LinkAtlas l Γ) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) : SmoothNormalSection A := by
  refine ⟨fun θ => ∑ i ∈ F, c i • (U i).val θ, ?_⟩
  intro j m
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact ContDiffOn.sum fun i _ => ((U i).property j m).const_smul (c i)

theorem finsetSmoothNormalSection_apply (A : LinkAtlas l Γ) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) (θ : Γ) :
    ((finsetSmoothNormalSection A F c U).val θ).val =
      ∑ i ∈ F, c i • ((U i).val θ).val := by
  simp only [finsetSmoothNormalSection, Submodule.coe_sum, Submodule.coe_smul]

theorem smoothLinkSobolev_finsetSmoothNormalSection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) :
    smoothLinkSobolev A hsphere s (finsetSmoothNormalSection A F c U) =
      ∑ i ∈ F, c i • smoothLinkSobolev A hsphere s (U i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let w := finsetSmoothNormalSection A ∅ c U
    have hw : ∀ θ : Γ, w.val θ = (0 : ℝ) • w.val θ + (0 : ℝ) • w.val θ := by
      intro θ
      simp only [w, finsetSmoothNormalSection, Finset.sum_empty, smul_zero, add_zero]
    simpa only [Finset.sum_empty, zero_smul, add_zero, w] using
      smoothLinkSobolev_linear_combination A hsphere s w w w 0 0 hw
  | insert i F hi ih =>
    have hw : ∀ θ : Γ, (finsetSmoothNormalSection A (insert i F) c U).val θ =
        c i • (U i).val θ + (1 : ℝ) • (finsetSmoothNormalSection A F c U).val θ := by
      intro θ
      simp only [finsetSmoothNormalSection, Finset.sum_insert hi, one_smul]
    rw [smoothLinkSobolev_linear_combination A hsphere s (U i)
      (finsetSmoothNormalSection A F c U) _ (c i) 1 hw, one_smul, ih, Finset.sum_insert hi]

theorem linkJacobiAt_finsetSmoothNormalSection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) (j : Fin A.count) (p : (A.param j).source) :
    linkJacobiAt A (finsetSmoothNormalSection A F c U) j p =
      ∑ i ∈ F, c i • linkJacobiAt A (U i) j p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let w := finsetSmoothNormalSection A ∅ c U
    have hw : ∀ θ : Γ, (w.val θ).val = (0 : ℝ) • (w.val θ).val + (0 : ℝ) • (w.val θ).val := by
      intro θ
      simp only [w, finsetSmoothNormalSection_apply, Finset.sum_empty, smul_zero, add_zero]
    simpa only [Finset.sum_empty, zero_smul, add_zero, w] using
      A.linkJacobiAt_linear_combination hsphere w w w 0 0 hw j p
  | insert i F hi ih =>
    have hw : ∀ θ : Γ, ((finsetSmoothNormalSection A (insert i F) c U).val θ).val =
        c i • ((U i).val θ).val + (1 : ℝ) • ((finsetSmoothNormalSection A F c U).val θ).val := by
      intro θ
      simp only [finsetSmoothNormalSection_apply, Finset.sum_insert hi, one_smul]
    rw [A.linkJacobiAt_linear_combination hsphere (U i) (finsetSmoothNormalSection A F c U)
      _ (c i) 1 hw j p, one_smul, ih, Finset.sum_insert hi]

theorem shiftedJacobi_finsetSmoothNormalSection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (F : Finset I) (c μ : I → ℝ)
    (U : I → SmoothNormalSection A) (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (shift : ℝ) (j : Fin A.count) (p : (A.param j).source) :
    ((finsetSmoothNormalSection A F (fun i => (shift + μ i) * c i) U).val ((A.param j) p.val)).val =
      shift • ((finsetSmoothNormalSection A F c U).val ((A.param j) p.val)).val -
        linkJacobiAt A (finsetSmoothNormalSection A F c U) j p := by
  rw [finsetSmoothNormalSection_apply, finsetSmoothNormalSection_apply,
    linkJacobiAt_finsetSmoothNormalSection A hsphere, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm shift (c i), ← smul_sub, sub_eq_add_neg, hU i j p, ← add_smul, smul_smul,
    mul_comm (c i) (shift + μ i)]

theorem exists_smooth_eigenmode_representatives (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (b : I → LinkJetL2 A 0) (μ : I → ℝ)
    (hb : ∀ i, b i ∈ linkEigenJets A (μ i)) :
    ∃ U : I → SmoothNormalSection A,
      (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) ∧
      (∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) := by
  choose U hU hrep using hb
  exact ⟨U, hU, fun i => smoothLinkSobolev_eq_of_ae A hsphere (U i) (hrep i)⟩

theorem smoothLinkSobolev_zero_finset_eigenmodes (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) (b : I → LinkJetL2 A 0)
    (hb : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) :
    (smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A F c U)).val =
      ∑ i ∈ F, c i • b i := by
  rw [smoothLinkSobolev_finsetSmoothNormalSection]
  change (linkSobolevSubspace A 0).subtype (∑ i ∈ F, c i • smoothLinkSobolev A hsphere 0 (U i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul ..).trans (congrArg (c i • ·) (hb i))

end Schauder
