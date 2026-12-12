import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedJacobiGraph
import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedProjection

/-! The completed Jacobi graph respects the angular projections. -/

namespace Schauder

open Filter MeasureTheory
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)} {I : Type*} [Fintype I]

private theorem ae_linkJetComponent_sub (A : LinkAtlas l Γ) {s j : ℕ}
    (h : j ≤ s) (u w : LinkSobolev A s) (i : Fin A.count) (a : Fin j → Fin d) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), (linkJetComponent A (u - w) j h i a) p =
      (linkJetComponent A u j h i a) p - (linkJetComponent A w j h i a) p :=
  Lp.coeFn_sub _ _

/-- The Jacobi graph is preserved under subtraction. -/
theorem has_jacobi_value_sub (A : LinkAtlas l Γ) (shift : ℝ) {r s : ℕ} (hr : 2 ≤ r)
    {u w : LinkSobolev A r} {v z : LinkSobolev A s}
    (huv : has_jacobi_value A shift hr u v) (hwz : has_jacobi_value A shift hr w z) :
    has_jacobi_value A shift hr (u - w) (v - z) := by
  intro i
  have h₂ := ae_all_iff.mpr
    (fun a : Fin d => ae_linkJetComponent_sub A hr u w i (fun _ => a))
  filter_upwards [huv i, hwz i, h₂, ae_linkJetComponent_sub A (Nat.zero_le r) u w i Fin.elim0,
    ae_linkJetComponent_sub A (Nat.zero_le s) v z i Fin.elim0] with p hu hw h₂ h₀ hv
  intro hp
  dsimp only at hu hw ⊢
  rw [hv, hu hp, hw hp, h₀]
  simp only [h₂, inner_sub_right, sub_smul, Finset.sum_sub_distrib, smul_sub]
  abel

/-- The unshifted equation gives the shifted equation by subtracting
the corresponding multiple of the input from the image. -/
theorem has_jacobi_value_sub_shift (A : LinkAtlas l Γ) (shift : ℝ) {r s : ℕ}
    (hr : 2 ≤ r) (hs : s ≤ r) {u : LinkSobolev A r} {v : LinkSobolev A s}
    (h : has_jacobi_value A 0 hr u v) :
    has_jacobi_value A shift hr u (v - shift • lowerLinkSobolevCLM A hs u) := by
  intro i
  have hcomp : linkJetComponent A (lowerLinkSobolevCLM A hs u) 0 (Nat.zero_le s) i Fin.elim0 =
      linkJetComponent A u 0 (Nat.zero_le r) i Fin.elim0 := by
    rw [linkJetComponent, lowerLinkSobolevCLM_val]
    rfl
  have hae : ∀ᵐ p ∂(volume : Measure (Vec l)),
      (linkJetComponent A (shift • lowerLinkSobolevCLM A hs u) 0 (Nat.zero_le s) i Fin.elim0) p =
        shift • (linkJetComponent A u 0 (Nat.zero_le r) i Fin.elim0) p := by
    rw [← hcomp]
    exact Lp.coeFn_smul _ _
  filter_upwards [h i, hae, ae_linkJetComponent_sub A (Nat.zero_le s) v
    (shift • lowerLinkSobolevCLM A hs u) i Fin.elim0] with p hu hp hsub
  intro hp'
  dsimp only at hu ⊢
  rw [hsub, hp, hu hp', zero_smul, sub_zero]

/-- Only the order-two stored jet is needed on the input side of the graph. -/
theorem has_jacobi_value_lower_input (A : LinkAtlas l Γ) (shift : ℝ)
    {r s t : ℕ} (h : s ≤ r) (hs : 2 ≤ s) (u : LinkSobolev A r) (v : LinkSobolev A t) :
    has_jacobi_value A shift hs (lowerLinkSobolevCLM A h u) v ↔
      has_jacobi_value A shift (hs.trans h) u v := by
  rw [has_jacobi_value_iff_lower_orders A shift hs,
    has_jacobi_value_iff_lower_orders A shift (hs.trans h) u]
  have hl : lowerLinkSobolevCLM A hs (lowerLinkSobolevCLM A h u) =
      lowerLinkSobolevCLM A (hs.trans h) u := by
    apply Subtype.ext
    rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
  -- State both sides in the common order-two graph before rewriting.
  change has_jacobi_value A shift (le_refl 2) (lowerLinkSobolevCLM A hs (lowerLinkSobolevCLM A h u))
      (lowerLinkSobolevCLM A (Nat.zero_le t) v) ↔
    has_jacobi_value A shift (le_refl 2) (lowerLinkSobolevCLM A (hs.trans h) u)
      (lowerLinkSobolevCLM A (Nat.zero_le t) v)
  rw [hl]

/-- Angular projection on a finite smooth eigenfamily commutes with the
shifted Jacobi graph at two possibly different Sobolev orders. -/
theorem finiteLinkModeProjection_has_shiftedJacobi_value (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (U : I → SmoothNormalSection A)
    (μ : I → ℝ) (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    {r s : ℕ} (hr : 2 ≤ r) {u : LinkSobolev A r} {v : LinkSobolev A s}
    (h : has_shifted_jacobi_value A k hr u v) :
    has_shifted_jacobi_value A k hr
      (finiteLinkModeProjection A hsphere U r u) (finiteLinkModeProjection A hsphere U s v) := by
  classical
  let c (i : I) := linkModeCoeff A u (smoothLinkSobolev A hsphere 0 (U i)).val
  have hcoef (i : I) : linkModeCoeff A v (smoothLinkSobolev A hsphere 0 (U i)).val =
      (-((k : ℝ) - 1) + μ i) * c i := by
    rw [show -((k : ℝ) - 1) + μ i = μ i - ((k : ℝ) - 1) by ring]
    exact linkModeCoeff_has_shiftedJacobi_value A hsphere k hr h (U i) (hU i)
  rw [finiteLinkModeProjection_apply, finiteLinkModeProjection_apply]
  simp_rw [hcoef]
  change has_jacobi_value A ((k : ℝ) - 1) hr
    (∑ i, c i • smoothLinkSobolev A hsphere r (U i))
    (∑ i, ((-((k : ℝ) - 1) + μ i) * c i) • smoothLinkSobolev A hsphere s (U i))
  rw [← smoothLinkSobolev_finsetSmoothNormalSection, ← smoothLinkSobolev_finsetSmoothNormalSection]
  exact has_jacobi_value_smoothLinkSobolev A hsphere _ hr _ _
    (shiftedJacobi_finsetSmoothNormalSection A hsphere Finset.univ c μ U hU (-((k : ℝ) - 1)))

end Schauder
