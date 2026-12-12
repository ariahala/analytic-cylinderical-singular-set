import Schauder.Estimates.Exceptional.ExceptionalNormalizedEquation
import Schauder.ExceptionalEstimate
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLifting
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiGraph
import Schauder.Geometry.Link.Jacobi.LinkJacobiImageUniqueness
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective
import Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets
import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothEigenmodes

/-! Coefficient extraction and the scalar equation on the exceptional modes. -/

namespace Schauder

open Set
open scoped ContDiff InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

noncomputable section

/-- Projection to a fixed angular mode is bounded in every Sobolev order. -/
def linkModeCoeffCLM (A : LinkAtlas l Γ) (s : ℕ) (v : LinkJetL2 A 0) :
    LinkSobolev A s →L[ℝ] ℝ :=
  (innerSL ℝ v).comp
    ((restrictLinkJetCLM A (Nat.zero_le s)).comp (linkSobolevSubspace A s).subtypeL)

theorem linkModeCoeffCLM_apply (A : LinkAtlas l Γ) {s : ℕ} (v : LinkJetL2 A 0)
    (u : LinkSobolev A s) : linkModeCoeffCLM A s v u = linkModeCoeff A u v := by
  change ⟪v, restrictLinkJetCLM A (Nat.zero_le s) u.val⟫_ℝ = _
  rw [restrictLinkJetCLM_eq_lowerLinkJet, linkModeCoeff, real_inner_comm]

theorem norm_linkModeCoeffCLM_le (A : LinkAtlas l Γ) (s : ℕ) (v : LinkJetL2 A 0) :
    ‖linkModeCoeffCLM A s v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖innerSL ℝ v (restrictLinkJetCLM A (Nat.zero_le s) u.val)‖ ≤ _
  exact ((innerSL ℝ v).le_opNorm _).trans (by
    rw [innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_left (norm_restrictLinkJetCLM_apply_le A _ _) (norm_nonneg _))

/-- A section whose value jet belongs to a finite orthonormal span is the
same finite sum of smooth eigenmodes in every stored Sobolev order. -/
theorem eq_sum_linkModeCoeff_smul_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
    (U : I → SmoothNormalSection A) (b : I → LinkJetL2 A 0)
    (hU : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i)
    (hb : Orthonormal ℝ b) {s : ℕ} (u : LinkSobolev A s)
    (hu : lowerLinkJet A (Nat.zero_le s) u ∈ Submodule.span ℝ (range b)) :
    u = ∑ i, linkModeCoeff A u (b i) • smoothLinkSobolev A hsphere s (U i) := by
  classical
  let w := lowerLinkJet A (Nat.zero_le s) u
  change w ∈ Submodule.span ℝ (range b) at hu
  rw [← Fintype.range_linearCombination] at hu
  obtain ⟨a, ha⟩ := hu
  rw [Fintype.linearCombination_apply] at ha
  have hcoeff (i : I) : linkModeCoeff A u (b i) = a i := by
    change ⟪w, b i⟫_ℝ = a i
    rw [← ha]
    simpa using hb.inner_left_fintype a i
  apply (lowerLinkSobolevCLM_injective A hsphere (Nat.zero_le s))
  apply Subtype.ext
  rw [lowerLinkSobolevCLM_val, ← smoothLinkSobolev_finsetSmoothNormalSection,
    lowerLinkSobolevCLM_val, lowerLinkJet_smoothLinkSobolev,
    smoothLinkSobolev_zero_finset_eigenmodes A hsphere _ _ U b hU]
  simpa only [hcoeff] using ha.symm

set_option maxHeartbeats 1000000 in
/-- The stored Jacobi equation on the finite span gives the scalar equation
for every smooth angular eigenjet. -/
theorem exceptional_scalar_equation_of_has_shifted_jacobi_value
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {I : Type*} [Fintype I] (U : I → SmoothNormalSection A)
    (b : I → LinkJetL2 A 0) (μ : I → ℝ)
    (hU : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i)
    (hEig : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (hbEig : ∀ i, b i ∈ linkEigenJets A (μ i)) (hb : Orthonormal ℝ b)
    {s k n : ℕ} (hs₂ : 2 ≤ s) {q f : Point n → LinkSobolev A s}
    {p : Point n} (hr : p.1 ≠ 0) (hq : ContDiffAt ℝ 2 q p)
    (hmem : lowerLinkJet A (Nat.zero_le s) (q p) ∈ Submodule.span ℝ (range b))
    (hPDE : has_shifted_jacobi_value A k hs₂ (q p)
      (p.1 • translationOp k (fun x => x.1 • q x) p - ((k : ℝ) - 1) • q p - f p))
    {ν : ℝ} {v : LinkJetL2 A 0} (hv : v ∈ linkEigenJets A ν) :
    normalizedSuperlinearBase k (fun x => linkModeCoeff A (q x) v) p +
        ((k : ℝ) - 1 - ν) * linkModeCoeff A (q p) v =
      linkModeCoeff A (f p) v := by
  classical
  let σ := (k : ℝ) - 1
  let a (i : I) := linkModeCoeff A (q p) (b i)
  let a' (i : I) := (μ i - σ) * a i
  let u := finsetSmoothNormalSection A Finset.univ a U
  let u' := finsetSmoothNormalSection A Finset.univ a' U
  have hqrep : q p = smoothLinkSobolev A hsphere s u := by
    rw [smoothLinkSobolev_finsetSmoothNormalSection]
    exact eq_sum_linkModeCoeff_smul_smoothLinkSobolev A hsphere U b hU hb _ hmem
  have hv' : has_jacobi_value A σ hs₂ (q p) (smoothLinkSobolev A hsphere 0 u') := by
    rw [hqrep]
    apply has_jacobi_value_smoothLinkSobolev
    simpa only [u, u', a', sub_eq_add_neg, add_comm] using
      shiftedJacobi_finsetSmoothNormalSection A hsphere Finset.univ a μ U hEig (-σ)
  rw [radial_smul_translationOp_sub_eq_normalizedSuperlinearBase k hr hq] at hPDE
  have heq := lowerLinkJet_eq_of_has_jacobi_value A hs₂ hPDE hv'
  have hsum : lowerLinkJet A (Nat.zero_le s) (q p) = ∑ i, a i • b i := by
    rw [hqrep, lowerLinkJet_smoothLinkSobolev,
      smoothLinkSobolev_zero_finset_eigenmodes A hsphere _ _ U b hU]
  have himg : lowerLinkJet A (Nat.zero_le 0) (smoothLinkSobolev A hsphere 0 u') =
      ∑ i, a' i • b i := by
    rw [lowerLinkJet_smoothLinkSobolev,
      smoothLinkSobolev_zero_finset_eigenmodes A hsphere _ _ U b hU]
  let L := linkModeCoeffCLM A s v
  have hL : (fun x => linkModeCoeff A (q x) v) = L ∘ q :=
    funext fun x => (linkModeCoeffCLM_apply A v (q x)).symm
  rw [hL, normalizedSuperlinearBase_comp_clm L k hq]
  have hact := congrArg (fun w : LinkJetL2 A 0 => ⟪v, w⟫_ℝ) heq
  change L (normalizedSuperlinearBase k q p - f p) =
    ⟪v, lowerLinkJet A (Nat.zero_le 0) (smoothLinkSobolev A hsphere 0 u')⟫_ℝ at hact
  rw [map_sub, ← real_inner_comm v, himg, sum_inner] at hact
  have hcoef : linkModeCoeff A (q p) v = ∑ i, ⟪a i • b i, v⟫_ℝ := by
    rw [linkModeCoeff, hsum, sum_inner]
  change _ + (σ - ν) * linkModeCoeff A (q p) v = _
  rw [hcoef, Finset.mul_sum]
  have hs : (∑ i, ⟪a' i • b i, v⟫_ℝ) =
      -(∑ i, (σ - ν) * ⟪a i • b i, v⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    by_cases h : μ i = ν
    · simp only [a', h]
      ring
    · rw [inner_eq_zero_of_mem_linkEigenJets A hsphere h (hbEig i) hv]
      ring
  rw [hs, show L (f p) = linkModeCoeff A (f p) v from linkModeCoeffCLM_apply A v (f p)] at hact
  linarith

end

end Schauder
