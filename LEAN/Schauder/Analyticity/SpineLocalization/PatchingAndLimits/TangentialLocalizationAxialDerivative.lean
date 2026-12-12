import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotJets

/-!
# Tangential derivative norms from coordinate bounds
-/

namespace Schauder.Analyticity

open Filter
open scoped BigOperators ContDiff Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the Euclidean spine variables, bounds on the coordinate columns
give an operator norm bound with a constant depending only on dimension. -/
theorem spine_opNorm_le_of_coordinate_bound (L : Vec n →L[ℝ] E)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i : Fin n, ‖L (EuclideanSpace.single i 1)‖ ≤ B) :
    ‖L‖ ≤ (n : ℝ) * B := by
  refine L.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hB) ?_
  intro x
  have hr : ∑ i : Fin n, x i • EuclideanSpace.single i 1 = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ i : Fin n, x i • L (EuclideanSpace.single i 1)‖ := by
      simp_rw [← map_smul, ← map_sum, hr]
    _ ≤ ∑ i : Fin n, ‖x i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ‖x‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_comm B ‖x‖, mul_assoc]

/-- The first derivative of a fixed-radius slice reads the axial
derivatives of the cylinder field. -/
theorem fderiv_spine_slice_apply {u : Point n → E} {r : ℝ} {y : Vec n}
    (hu : DifferentiableAt ℝ u (r, y)) (v : Vec n) :
    fderiv ℝ (fun y => u (r, y)) y v = dirDeriv (0, v) u (r, y) := by
  let P : Vec n →L[ℝ] Point n :=
    (0 : Vec n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Vec n))
  have hp : HasFDerivAt (fun y : Vec n => (r, y)) P y := by
    have h := (P.hasFDerivAt (x := y)).const_add ((r, 0) : Point n)
    simpa only [P, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have h := hu.hasFDerivAt.comp y hp
  exact congrArg (fun A : Vec n →L[ℝ] E => A v) h.fderiv

/-- The two Fréchet derivative slots of a fixed-radius slice are the
corresponding axial slots of the cylinder Hessian. -/
theorem fderiv_fderiv_spine_slice_apply {u : Point n → E} {r : ℝ} {y : Vec n}
    (hu : ContDiffAt ℝ 2 u (r, y)) (v w : Vec n) :
    fderiv ℝ (fderiv ℝ (fun a => u (r, a))) y v w =
      dirDeriv (0, v) (dirDeriv (0, w) u) (r, y) := by
  let g (a : Vec n) := u (r, a)
  let D := ContinuousLinearMap.apply ℝ E w
  have hl : ContDiff ℝ 2 (fun a : Vec n => (r, a)) := by fun_prop
  have hg : ContDiffAt ℝ 2 g y := by
    change ContDiffAt ℝ 2 (u ∘ fun a : Vec n => (r, a)) y
    exact hu.comp y hl.contDiffAt
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDer : DifferentiableAt ℝ (dirDeriv (0, w) u) (r, y) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hnear : D ∘ (fderiv ℝ g) =ᶠ[𝓝 y] fun a => dirDeriv (0, w) u (r, a) := by
    have hcont : ContinuousAt (fun a : Vec n => (r, a)) y := hl.continuous.continuousAt
    filter_upwards [hcont.eventually (hu.eventually (by norm_num))] with a ha
    exact fderiv_spine_slice_apply (ha.differentiableAt (by norm_num)) w
  calc
    _ = fderiv ℝ (D ∘ fderiv ℝ g) y v := by
      rw [D.fderiv_comp_left hg', ContinuousLinearMap.comp_apply]
      rfl
    _ = fderiv ℝ (fun a => dirDeriv (0, w) u (r, a)) y v :=
      congrArg (fun A : Vec n →L[ℝ] E => A v) hnear.fderiv_eq
    _ = _ := fderiv_spine_slice_apply hDer v

/-- At a fixed positive radius, the tangential second-derivative
increment is bounded by the increment of the weighted cylinder Hessian. -/
theorem norm_sub_spine_slice_hessian_le {u : Point n → E} {r : ℝ} (hr : 0 < r)
    {y z : Vec n} (hy : ContDiffAt ℝ 2 u (r, y)) (hz : ContDiffAt ℝ 2 u (r, z)) :
    ‖fderiv ℝ (fderiv ℝ (fun a => u (r, a))) y - fderiv ℝ (fderiv ℝ (fun a => u (r, a))) z‖ ≤
      (n : ℝ) ^ 2 * (‖weightedHessian u (r, y) - weightedHessian u (r, z)‖ / r) := by
  let L := fderiv ℝ (fderiv ℝ (fun a => u (r, a))) y - fderiv ℝ (fderiv ℝ (fun a => u (r, a))) z
  let W := weightedHessian u (r, y) - weightedHessian u (r, z)
  let B := ‖W‖ / r
  have hB : 0 ≤ B := div_nonneg (norm_nonneg _) hr.le
  have hEntry (i j : Fin n) : ‖L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ B := by
    have hW : ‖W i.succ j.succ‖ ≤ ‖W‖ :=
      (PiLp.norm_apply_le (W i.succ) j.succ).trans (PiLp.norm_apply_le W i.succ)
    have hEq : W i.succ j.succ = r • L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      change r • dirDeriv (tangentDir i) (dirDeriv (tangentDir j) u) (r, y) -
        r • dirDeriv (tangentDir i) (dirDeriv (tangentDir j) u) (r, z) = _
      simp only [L, sub_apply, fderiv_fderiv_spine_slice_apply hy,
        fderiv_fderiv_spine_slice_apply hz, tangentDir, smul_sub]
    rw [hEq, norm_smul, Real.norm_of_nonneg hr.le, mul_comm] at hW
    exact (le_div_iff₀ hr).mpr hW
  have hL : ‖L‖ ≤ (n : ℝ) * ((n : ℝ) * B) := by
    apply spine_opNorm_le_of_coordinate_bound L (mul_nonneg (Nat.cast_nonneg _) hB)
    intro i
    exact spine_opNorm_le_of_coordinate_bound _ hB (hEntry i)
  simpa only [pow_two, mul_assoc] using hL

end Schauder.Analyticity
