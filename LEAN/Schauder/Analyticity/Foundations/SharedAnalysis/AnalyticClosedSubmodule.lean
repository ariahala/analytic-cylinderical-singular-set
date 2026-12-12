import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Analysis.Analytic.IteratedFDeriv

/-! Analyticity of a germ with values in a closed submodule. -/

namespace Schauder.Analyticity

open Filter
open scoped BigOperators ContDiff Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A submodule-valued function is analytic when its ambient values agree
near the base point with an analytic function and the submodule is closed. -/
theorem analyticAt_of_eventuallyEq_subtype_val (S : Submodule ℝ G) (hS : IsClosed (S : Set G))
    {f : E → G} {g : E → S} {x : E} (hf : AnalyticAt ℝ f x)
    (hfg : (fun y => (g y : G)) =ᶠ[𝓝 x] f) : AnalyticAt ℝ g x := by
  letI : IsClosed (S : Set G) := hS
  let F (y : E) : G := g y
  have hF : AnalyticAt ℝ F x := hf.congr hfg.symm
  have hSmooth : ContDiffAt ℝ ∞ F x := hF.contDiffAt
  have hQuot : S.mkQL ∘ F = fun _ => (0 : G ⧸ S) := by
    funext y
    change S.mkQL (g y : G) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (g y).property
  have hDeriv (n : ℕ) (u : Fin n → E) : iteratedFDeriv ℝ n F x u ∈ S := by
    cases n with
    | zero =>
      rw [iteratedFDeriv_zero_apply]
      exact (g x).property
    | succ n =>
      have h := S.mkQL.iteratedFDeriv_comp_left (f := F) (x := x) (i := n + 1) hSmooth (by simp)
      rw [hQuot, iteratedFDeriv_succ_const] at h
      have hZero : S.mkQL (iteratedFDeriv ℝ (n + 1) F x u) = 0 :=
        (DFunLike.congr_fun h u).symm
      rwa [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hZero
  obtain ⟨p, r, hp⟩ := hF
  let p' : FormalMultilinearSeries ℝ E G := fun n =>
    (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F x
  have hp' : HasFPowerSeriesOnBall F p' x r := hp.inv_factorial_smul_iteratedFDeriv
  have hCoeff (n : ℕ) (u : Fin n → E) : p' n u ∈ S := by
    change (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F x u ∈ S
    exact S.smul_mem _ (hDeriv n u)
  let q : FormalMultilinearSeries ℝ E S := fun n => (p' n).codRestrict S (hCoeff n)
  have hEval (n : ℕ) (u : Fin n → E) : (q n u : G) = p' n u := rfl
  have hNorm (n : ℕ) : ‖q n‖ ≤ ‖p' n‖ := by
    refine (q n).opNorm_le_bound (norm_nonneg _) fun u => ?_
    change ‖(q n u : G)‖ ≤ ‖p' n‖ * ∏ j, ‖u j‖
    rw [hEval]
    exact (p' n).le_opNorm u
  refine ⟨q, r, hp'.r_le.trans (FormalMultilinearSeries.radius_le_of_le hNorm), hp'.r_pos, ?_⟩
  intro y hy
  rw [HasSum, tendsto_subtype_rng]
  simpa only [HasSum, Submodule.coe_sum, hEval] using hp'.hasSum hy

end Schauder.Analyticity
