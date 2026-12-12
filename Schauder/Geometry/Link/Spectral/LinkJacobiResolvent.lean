import Schauder.Geometry.Link.Spectral.LinkJacobiResolventForm
import Schauder.Geometry.Link.Spectral.LinkExceptionalRellich
import Schauder.Geometry.Link.Sobolev.LinkFirstSobolevValueInjective
import Schauder.Geometry.Link.Sobolev.LinkSobolevLowerDenseRange
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The compact weak resolvent on the angular order-zero Sobolev space. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A positive shift of the Jacobi operator has a compact, symmetric, injective
weak inverse. Its lift takes values in the first-order Sobolev space. -/
theorem exists_compact_shiftedJacobi_resolvent (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ (shift : ℝ) (H : LinkSobolev A 0 →L[ℝ] LinkSobolev A 1)
      (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0),
      1 ≤ shift ∧ R = (lowerLinkSobolevCLM A (Nat.zero_le 1)).comp H ∧
      IsCompactOperator R ∧ R.IsSymmetric ∧ Function.Injective R ∧
      ∀ (f : LinkSobolev A 0) (u : shiftedJacobiSmoothCore A hsphere shift),
        ⟪R f, shiftedJacobiCoreImage A hsphere shift u⟫_ℝ =
          ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift u)⟫_ℝ := by
  letI : CompleteSpace (LinkSobolev A 1) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 1 : Set (LinkJetL2 A 1))).completeSpace_coe
  letI : CompleteSpace (LinkSobolev A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  obtain ⟨shift, Q, hs, hco, hS, hQ⟩ := exists_coercive_shiftedJacobi_form A hsphere
  let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
  let H : LinkSobolev A 0 →L[ℝ] LinkSobolev A 1 :=
    hco.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp L.adjoint
  let R := L.comp H
  have heq (f : LinkSobolev A 0) (v : LinkSobolev A 1) : Q (H f) v = ⟪f, L v⟫_ℝ := by
    rw [← hco.continuousLinearEquivOfBilin_apply, show hco.continuousLinearEquivOfBilin (H f) =
      L.adjoint f from hco.continuousLinearEquivOfBilin.apply_symm_apply _, L.adjoint_inner_left]
  refine ⟨shift, H, R, hs, rfl, ?_, ?_, ?_, ?_⟩
  · exact (A.isCompactOperator_lowerLinkSobolevCLM_one_zero hsphere).comp_clm H
  · intro f g
    change ⟪L (H f), g⟫_ℝ = ⟪f, L (H g)⟫_ℝ
    rw [real_inner_comm g (L (H f)), ← heq, ← heq]
    exact hS _ _
  · apply (injective_iff_map_eq_zero R).mpr
    intro f hf
    change L (H f) = 0 at hf
    have hzero : H f = 0 :=
      (lowerLinkSobolevCLM_zero_one_injective A hsphere) (hf.trans (map_zero L).symm)
    have horth (v : LinkSobolev A 1) : ⟪f, L v⟫_ℝ = 0 := by
      rw [← heq, hzero, map_zero, zero_apply]
    have hclosed : IsClosed {x : LinkSobolev A 0 | ⟪f, x⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hdense : DenseRange L := denseRange_lowerLinkSobolevCLM A hsphere (Nat.zero_le 1)
    have hself : ⟪f, f⟫_ℝ = 0 := hdense.induction_on (p := fun x => ⟪f, x⟫_ℝ = 0)
      f hclosed horth
    exact inner_self_eq_zero.mp hself
  · intro f u
    let j := shiftedJacobiCoreDomain A hsphere shift
    let t := shiftedJacobiCoreImage A hsphere shift
    change ⟪L (H f), t u⟫_ℝ = ⟪f, L (j u)⟫_ℝ
    calc
      _ = ⟪t u, L (H f)⟫_ℝ := real_inner_comm (t u) (L (H f))
      _ = shiftedJacobiCoreForm A hsphere shift u (H f) :=
        (shiftedJacobiCoreForm_apply A hsphere shift u (H f)).symm
      _ = Q (j u) (H f) := congrArg (fun B : LinkSobolev A 1 →L[ℝ] ℝ => B (H f)) (hQ u).symm
      _ = Q (H f) (j u) := hS _ _
      _ = _ := heq f (j u)

end Schauder
