import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartThirdDerivativeForcing
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-! # A uniform interior estimate for quotients of scalar chart solutions -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

noncomputable section

variable {n : ℕ}

local notation "E" => Vec (n+1)
private abbrev e (k : Fin (n+1)) : E := EuclideanSpace.single k 1

/-- Interior Schauder applied to the classical finite differences. The constants in
the preliminary Hölder bounds for their Hessians may diverge as the step tends to
zero. The bound on the smaller ball is uniform in the step. -/
theorem exists_holderOnWith_hessian_chartDiffQuot {c : E} {r lam Λ : ℝ} {β H : ℝ≥0}
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1) (k : Fin (n+1))
    {z F : E → ℝ} {a : Fin (n+1) → Fin (n+1) → E → ℝ}
    (hz : ContDiffOn ℝ 2 z (ball c (4*r))) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball c (4*r)))
    (hF : ContDiffOn ℝ 1 F (ball c (4*r)))
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 z) (closedBall c (3*r)))
    (hDa : ∀ i j, ∃ K, HolderOnWith K β (fderiv ℝ (a i j)) (closedBall c (3*r)))
    (hDF : ∃ K, HolderOnWith K β (fderiv ℝ F) (closedBall c (3*r)))
    (heq : ∀ x ∈ closedBall c (3*r), ∑ i, ∑ j, a i j x * chartPartial i (chartPartial j z) x = F x)
    (hell : TauCeti.PDE.UniformlyEllipticOn (ball c (2*r)) (fun x => Matrix.of fun i j => a i j x) lam Λ) :
    ∃ C : ℝ≥0, ∀ h, 0 < h → h ≤ r → HolderOnWith C β
      (iteratedFDeriv ℝ 2 (chartDiffQuot k h z)) (closedBall c r) := by
  classical
  let S := closedBall c (3*r)
  have hS4 : S ⊆ ball c (4*r) := closedBall_subset_ball (by linarith)
  have h23 : ball c (2*r) ⊆ S := (ball_subset_ball (by linarith : 2*r ≤ 3*r)).trans ball_subset_closedBall
  have hzc {y : E} (hy : y ∈ S) : ContDiffAt ℝ 2 z y := hz.contDiffAt (isOpen_ball.mem_nhds (hS4 hy))
  obtain ⟨Mu, hMu⟩ := ((hz.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono hS4).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose A hA using fun i j => ((ha i j).mono hS4).exists_holderOnWith
    (convex_closedBall _ _) (isCompact_closedBall _ _) hβ₁.le
  let Ka := ∑ i, ∑ j, A i j
  have hKa (i j : Fin (n+1)) : A i j ≤ Ka :=
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun t => ∑ j, A t j) (fun _ _ => bot_le) (Finset.mem_univ i))
  obtain ⟨K, hK⟩ := exists_holderOnWith_chartDiffQuot_operator hr hβ k hz ha hF hH hDa hDF heq
  let M := ((Ka : ℝ) * r ^ (β : ℝ)).toNNReal
  obtain ⟨C, -, hC⟩ := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
    (n := n) hβ hβ₁ lam Λ M
  refine ⟨(C * (r ^ (-(2 + (β : ℝ))) * Mu + K)).toNNReal, fun h hh hhr => ?_⟩
  have hstep : ‖h • e k‖ ≤ r := by simpa [e, norm_smul, Real.norm_of_nonneg hh.le] using hhr
  have htr {x : E} (hx : x ∈ ball c (2*r)) : x+h • e k ∈ S :=
    ball_subset_closedBall (chartDiffQuot_shift_mem hx hstep)
  apply hC hr hell (fun i j => ((hA i j).mono h23).mono_const (hKa i j)) (Real.le_coe_toNNReal _)
  · intro x hx
    have ht := (hzc (htr hx)).comp x (contDiffAt_id.add contDiffAt_const)
    exact ((contDiffAt_const (c := h⁻¹)).smul (ht.sub (hzc (h23 hx)))).contDiffWithinAt
  · intro x hx
    exact norm_chartDiffQuot_le_of_lipschitz k hh hhr hMu hx
  · intro ρ hρ
    have hρ₂ : closedBall c ρ ⊆ ball c (2*r) := closedBall_subset_ball hρ
    have ht : HolderOnWith H β (fun x => iteratedFDeriv ℝ 2 z (x+h • e k)) (closedBall c ρ) :=
      fun x hx y hy => by
        simpa only [edist_add_right] using hH.edist_le (htr (hρ₂ hx)) (htr (hρ₂ hy))
    have hd := ht.sub (hH.mono (hρ₂.trans h23))
    have hscale := (lipschitzWith_smul (β := (Vec (n+1) [×2]→L[ℝ] ℝ)) h⁻¹).holderWith.comp_holderOnWith hd
    rw [one_mul] at hscale
    refine ⟨_, hscale.congr fun x hx => ?_⟩
    exact (iteratedFDeriv_two_chartDiffQuot k h (hzc (h23 (hρ₂ hx))) (hzc (htr (hρ₂ hx)))).symm
  · simpa only [Matrix.of_apply, smul_eq_mul, chartHessianEntry, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hK h hh hhr

end

end Schauder.Analyticity
