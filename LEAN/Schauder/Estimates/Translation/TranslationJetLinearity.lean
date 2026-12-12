import Schauder.Basic

namespace Schauder

open Filter Set
open scoped BigOperators Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dirDeriv_sub_local (a : Point n) (u v : Point n → E) {p : Point n}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    dirDeriv a (u - v) p = dirDeriv a u p - dirDeriv a v p := by
  unfold dirDeriv
  rw [fderiv_sub hu hv, sub_apply]

private theorem dirDeriv_dirDeriv_sub_local (a b : Point n) (u v : Point n → E) {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    dirDeriv a (dirDeriv b (u - v)) p =
      dirDeriv a (dirDeriv b u) p - dirDeriv a (dirDeriv b v) p := by
  have he : dirDeriv b (u - v) =ᶠ[𝓝 p] dirDeriv b u - dirDeriv b v := by
    filter_upwards [hu.eventually (by decide), hv.eventually (by decide)] with q huq hvq
    exact dirDeriv_sub_local b u v (huq.differentiableAt (by decide))
      (hvq.differentiableAt (by decide))
  have hDu : DifferentiableAt ℝ (dirDeriv b u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by decide)
  have hDv : DifferentiableAt ℝ (dirDeriv b v) p :=
    ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by decide)
  calc
    _ = dirDeriv a (dirDeriv b u - dirDeriv b v) p := by
      change fderiv ℝ (dirDeriv b (u - v)) p a = fderiv ℝ (dirDeriv b u - dirDeriv b v) p a
      rw [he.fderiv_eq]
    _ = _ := dirDeriv_sub_local a _ _ hDu hDv

/-- At a `C²` point the translation operator commutes with subtraction. -/
theorem translationOp_sub (k : ℕ) (u v : Point n → E) {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    translationOp k (u - v) p = translationOp k u p - translationOp k v p := by
  simp only [translationOp, dirDeriv_dirDeriv_sub_local _ _ u v hu hv,
    dirDeriv_sub_local _ u v (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)),
    smul_sub, Finset.sum_sub_distrib]
  abel

/-- At a `C²` point both cylinder derivative arrays commute with subtraction. -/
theorem cylinder_jets_sub (u v : Point n → E) {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    cylGradient (u - v) p = cylGradient u p - cylGradient v p ∧
      weightedHessian (u - v) p = weightedHessian u p - weightedHessian v p := by
  constructor
  · ext i
    exact dirDeriv_sub_local _ u v (hu.differentiableAt (by decide))
      (hv.differentiableAt (by decide))
  · ext i j
    change p.1 • dirDeriv _ (dirDeriv _ (u - v)) p =
      p.1 • dirDeriv _ (dirDeriv _ u) p - p.1 • dirDeriv _ (dirDeriv _ v) p
    rw [dirDeriv_dirDeriv_sub_local _ _ u v hu hv, smul_sub]

end Schauder
