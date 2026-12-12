import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientData
import TauCeti.Analysis.Calculus.Gradient

/-! # Recovering the Hölder Hessian from scalar gradient estimates -/

namespace Schauder.Analyticity

open Set
open scoped Gradient NNReal

noncomputable section

variable {l d : ℕ}

private theorem norm_le_sum_projected_norm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec l) (Vec d)) :
    ‖T‖ ≤ ∑ j : Fin d, ‖(EuclideanSpace.proj j).compContinuousMultilinearMap T‖ := by
  apply T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro m
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖T m‖ = ‖∑ j, b.repr (T m) j • b j‖ := congrArg norm (b.sum_repr _).symm
    _ ≤ ∑ j, ‖b.repr (T m) j • b j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖(EuclideanSpace.proj j).compContinuousMultilinearMap T‖ * ∏ i, ‖m i‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, b.orthonormal.norm_eq_one j, mul_one]
      exact ((EuclideanSpace.proj j).compContinuousMultilinearMap T).le_opNorm m
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Hölder estimates for the gradients of the first derivatives of each
scalar coordinate control the full ambient Hessian in multilinear operator norm. -/
theorem exists_holderOnWith_hessian_of_chartPartial_gradients {s : Set (Vec l)}
    {u : Vec l → Vec d} {β : ℝ≥0} (hu : ∀ x ∈ s, ContDiffAt ℝ 2 u x)
    (h : ∀ (j : Fin d) (k : Fin l), ∃ H : ℝ≥0, HolderOnWith H β
      (∇ (chartPartial k (fun x => (u x) j))) s) :
    ∃ H : ℝ≥0, HolderOnWith H β (iteratedFDeriv ℝ 2 u) s := by
  classical
  choose H hH using h
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  let L (j : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hscalar (j : Fin d) : ∃ C : ℝ≥0, HolderOnWith C β (iteratedFDeriv ℝ 2 (L j ∘ u)) s := by
    let B := ∑ k, H j k
    refine ⟨_, b.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le (D := (B : ℝ)) B.coe_nonneg
      (fun x hx => ?_) (fun k x hx y hy => ?_)⟩
    · have hz := (L j).contDiff.contDiffAt.comp x (hu x hx)
      exact (hz.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    · have hB : H j k ≤ B := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
      have hdist := (hH j k).dist_le hx hy
      simp only [b, EuclideanSpace.basisFun_apply]
      exact hdist.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity))
  choose C hC using hscalar
  refine ⟨∑ j, C j, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  rw [dist_eq_norm, NNReal.coe_sum, Finset.sum_mul]
  refine (norm_le_sum_projected_norm _).trans (Finset.sum_le_sum fun j _ => ?_)
  have heq :
      (L j).compContinuousMultilinearMap (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) =
        iteratedFDeriv ℝ 2 (L j ∘ u) x - iteratedFDeriv ℝ 2 (L j ∘ u) y := by
    rw [(L j).iteratedFDeriv_comp_left (hu x hx) le_rfl,
      (L j).iteratedFDeriv_comp_left (hu y hy) le_rfl]
    ext
    simp
  rw [show EuclideanSpace.proj j = L j from rfl, heq, ← dist_eq_norm]
  exact (hC j).dist_le hx hy

end

end Schauder.Analyticity
