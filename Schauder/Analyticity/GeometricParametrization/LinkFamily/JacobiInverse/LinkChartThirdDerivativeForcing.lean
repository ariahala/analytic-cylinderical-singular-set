import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartThirdDerivativeQuotient
import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Analysis.Normed.Operator.Holder

/-! # Hölder forcing of the finite-difference chart equation -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

noncomputable section

variable {n : ℕ}

private abbrev e (i : Fin n) : Vec n := EuclideanSpace.single i 1

/-- The scalar Hessian entry in two chart directions. -/
def chartHessianEntry (i j : Fin n) (f : Vec n → ℝ) (x : Vec n) : ℝ :=
  iteratedFDeriv ℝ 2 f x ![e i, e j]

theorem chartHessianEntry_eq_chartPartial {x : Vec n} {f : Vec n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    chartHessianEntry i j f x = chartPartial i (chartPartial j f) x := by
  have h := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have he := h.clm_apply (hasFDerivAt_const (x := x) (e j))
  change chartHessianEntry i j f x = fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)
  rw [he.fderiv]
  simp [chartHessianEntry, iteratedFDeriv_two_apply]

private theorem holderOnWith_entry {H β : ℝ≥0} {f : Vec n → ℝ} {s : Set (Vec n)}
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 f) s) (i j : Fin n) :
    ∃ K, HolderOnWith K β (chartHessianEntry i j f) s := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Vec n) ℝ ![e i, e j]
  refine ⟨‖L‖₊ * H, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  change dist (L (iteratedFDeriv ℝ 2 f x)) (L (iteratedFDeriv ℝ 2 f y)) ≤ _
  calc
    _ ≤ ‖L‖₊ * dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) := L.lipschitzWith.dist_le_mul _ _
    _ ≤ (‖L‖₊ : ℝ) * (H * dist x y ^ (β : ℝ)) :=
      mul_le_mul_of_nonneg_left (hH.dist_le hx hy) (norm_nonneg _)
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]

private theorem holderOnWith_sum {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {ι : Type*} [Fintype ι] {f : ι → X → ℝ} {C : ι → ℝ≥0} {β : ℝ≥0}
    (hf : ∀ i, HolderOnWith (C i) β (f i) s) :
    HolderOnWith (∑ i, C i) β (fun x => ∑ i, f i x) s := by
  apply HolderWith.restrict_iff.mp
  exact HolderWith.sum (fun i _ => HolderWith.restrict_iff.mpr (hf i))

/-- The principal operator of a translated quotient is the quotient of the
forcing minus products of coefficient quotients and translated Hessian entries. -/
theorem chartDiffQuot_equation {x : Vec n} {h : ℝ} (k : Fin n) {z F : Vec n → ℝ}
    {a : Fin n → Fin n → Vec n → ℝ}
    (hx : ContDiffAt ℝ 2 z x) (hs : ContDiffAt ℝ 2 z (x+h • e k))
    (h0 : ∑ i, ∑ j, a i j x * chartHessianEntry i j z x = F x)
    (h1 : ∑ i, ∑ j, a i j (x+h • e k) * chartHessianEntry i j z (x+h • e k) = F (x+h • e k)) :
    ∑ i, ∑ j, a i j x * chartHessianEntry i j (chartDiffQuot k h z) x =
      chartDiffQuot k h F x - ∑ i, ∑ j, chartDiffQuot k h (a i j) x *
        chartHessianEntry i j z (x+h • e k) := by
  have hentry (i j : Fin n) : chartHessianEntry i j (chartDiffQuot k h z) x =
      h⁻¹ * (chartHessianEntry i j z (x+h • e k) - chartHessianEntry i j z x) := by
    simp only [chartHessianEntry, iteratedFDeriv_two_chartDiffQuot k h hx hs,
      chartDiffQuot, smul_apply, sub_apply,
      smul_eq_mul]
  simp only [hentry, chartDiffQuot, smul_eq_mul]
  rw [← h0, ← h1, mul_sub]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A single Hölder constant controls the contracted forcing for *all* positive
steps up to the chart radius. The input uses only first derivatives of the
coefficients and the forcing and second derivatives of the solution. -/
theorem exists_holderOnWith_chartDiffQuot_operator {c : Vec n} {r : ℝ} {β H : ℝ≥0}
    (hr : 0 < r) (hβ : 0 < β) (k : Fin n) {z F : Vec n → ℝ} {a : Fin n → Fin n → Vec n → ℝ}
    (hz : ContDiffOn ℝ 2 z (ball c (4*r))) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball c (4*r)))
    (hF : ContDiffOn ℝ 1 F (ball c (4*r)))
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 z) (closedBall c (3*r)))
    (hDa : ∀ i j, ∃ K, HolderOnWith K β (fderiv ℝ (a i j)) (closedBall c (3*r)))
    (hDF : ∃ K, HolderOnWith K β (fderiv ℝ F) (closedBall c (3*r)))
    (heq : ∀ x ∈ closedBall c (3*r), ∑ i, ∑ j, a i j x * chartPartial i (chartPartial j z) x = F x) :
    ∃ K, ∀ h, 0 < h → h ≤ r → HolderOnWith K β
      (fun x => ∑ i, ∑ j, a i j x * chartHessianEntry i j (chartDiffQuot k h z) x) (ball c (2*r)) := by
  classical
  let S := closedBall c (3*r)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hS4 : S ⊆ ball c (4*r) := closedBall_subset_ball (by linarith)
  have h34 : ball c (3*r) ⊆ ball c (4*r) := ball_subset_ball (by linarith)
  have h23 : ball c (2*r) ⊆ S := (ball_subset_ball (by linarith : 2*r ≤ 3*r)).trans ball_subset_closedBall
  choose A hA using hDa
  obtain ⟨B, hB⟩ := hDF
  choose L hL using fun i j => ((ha i j).mono hS4).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) hSc
  choose J hJ using fun i j => holderOnWith_entry hH i j
  choose M hM using fun i j => hSc.exists_bound_of_continuousOn ((hJ i j).continuousOn hβ)
  let P (i j : Fin n) := ‖ContinuousLinearMap.mul ℝ ℝ‖₊ *
    (L i j * J i j + (M i j).toNNReal * A i j)
  refine ⟨B + ∑ i, ∑ j, P i j, fun h hh hhr => ?_⟩
  have hstep : ‖h • e k‖ ≤ r := by simpa [e, norm_smul, Real.norm_of_nonneg hh.le] using hhr
  have hshift {x : Vec n} (hx : x ∈ ball c (2*r)) : x + h • e k ∈ S :=
    ball_subset_closedBall (chartDiffQuot_shift_mem hx hstep)
  have hprod (i j : Fin n) : HolderOnWith (P i j) β
      (fun x => chartDiffQuot k h (a i j) x * chartHessianEntry i j z (x+h • e k)) (ball c (2*r)) := by
    have htr : HolderOnWith (J i j) β (fun x => chartHessianEntry i j z (x+h • e k)) (ball c (2*r)) :=
      fun x hx y hy => by simpa only [edist_add_right] using (hJ i j).edist_le (hshift hx) (hshift hy)
    exact (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂
      (holderOnWith_chartDiffQuot_of_fderiv k hh hhr (((ha i j).mono h34).differentiableOn one_ne_zero) (hA i j))
      htr (fun x hx => norm_chartDiffQuot_le_of_lipschitz k hh hhr (hL i j) hx)
      (fun x hx => (hM i j _ (hshift hx)).trans (Real.le_coe_toNNReal _))
  have hsum := holderOnWith_sum (fun i => holderOnWith_sum (hprod i))
  have hf := holderOnWith_chartDiffQuot_of_fderiv k hh hhr ((hF.mono h34).differentiableOn one_ne_zero) hB
  apply (hf.sub hsum).congr
  intro x hx
  have hzc {y : Vec n} (hy : y ∈ S) := hz.contDiffAt (isOpen_ball.mem_nhds (hS4 hy))
  have he {y : Vec n} (hy : y ∈ S) :
      ∑ i, ∑ j, a i j y * chartHessianEntry i j z y = F y := by
    simpa only [chartHessianEntry_eq_chartPartial (hzc hy)] using heq y hy
  exact (chartDiffQuot_equation k (hzc (h23 hx)) (hzc (hshift hx)) (he (h23 hx)) (he (hshift hx))).symm

end

end Schauder.Analyticity
