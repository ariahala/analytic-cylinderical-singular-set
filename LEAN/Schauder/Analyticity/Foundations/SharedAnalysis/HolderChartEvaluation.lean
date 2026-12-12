import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smooth evaluation of higher Hölder chart functions -/

namespace Schauder.Analyticity

open Asymptotics ContinuousLinearMap Filter Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

noncomputable section

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded evaluation operator at an ambient point of an open chart,
extended by zero outside the chart. -/
def chartEvalL (Ω : Opens E) (k : ℕ) (α : ℝ≥0) (x : E) : CkHolderSpaceOn k α Ω F →L[ℝ] F := by
  classical
  exact if hx : x ∈ (Ω : Set E) then
    LinearMap.mkContinuous
      { toFun := fun u => u ⟨x, hx⟩
        map_add' := fun u v => congrFun (CkHolderSpaceOn.coe_add u v) ⟨x, hx⟩
        map_smul' := fun c u => congrFun (CkHolderSpaceOn.coe_smul c u) ⟨x, hx⟩ }
      1 (fun u => by
        change ‖u ⟨x, hx⟩‖ ≤ 1 * ‖u‖
        simpa only [one_mul] using u.norm_apply_le ⟨x, hx⟩)
    else 0

theorem chartEvalL_apply {Ω : Opens E} {k : ℕ} {α : ℝ≥0} {x : E}
    (hx : x ∈ (Ω : Set E)) (u : CkHolderSpaceOn k α Ω F) :
    chartEvalL Ω k α x u = u ⟨x, hx⟩ := by
  classical
  rw [chartEvalL, dite_eq_left hx]
  rfl

private theorem chartEvalL_apply_extend {Ω : Opens E} {k : ℕ} {α : ℝ≥0} {x : E}
    (hx : x ∈ (Ω : Set E)) (u : CkHolderSpaceOn k α Ω F) :
    chartEvalL Ω k α x u = u.extend x :=
  (chartEvalL_apply hx u).trans (u.extend_apply ⟨x, hx⟩).symm

private theorem norm_chartEvalL_sub_le {Ω : Opens E} {α : ℝ≥0} (k : ℕ)
    {S : Set E} (hS : Convex ℝ S) (hSΩ : S ⊆ (Ω : Set E)) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖chartEvalL (F := F) Ω (k + 1) α y - chartEvalL Ω (k + 1) α x‖ ≤ ‖y - x‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro u
  simp only [sub_apply, chartEvalL_apply_extend (hSΩ hy), chartEvalL_apply_extend (hSΩ hx)]
  rw [mul_comm]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := S) (f := u.extend)
    (fun z hz => (u.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds (hSΩ hz))).differentiableAt
      (by exact_mod_cast k.succ_ne_zero)) (fun z hz => ?_) hS hx hy
  rw [← norm_iteratedFDeriv_one]
  exact u.norm_iteratedFDeriv_extend_le (show 1 ≤ k + 1 by omega) ⟨z, hSΩ hz⟩

private def chartEvalFDerivL (Ω : Opens E) (k : ℕ) (α : ℝ≥0) (x : E) :
    E →L[ℝ] (CkHolderSpaceOn (k + 2) α Ω F →L[ℝ] F) :=
  ((chartEvalL Ω (k + 1) α x).comp chartFDerivL).flip

private theorem chartEvalFDerivL_apply {Ω : Opens E} {k : ℕ} {α : ℝ≥0} {x : E}
    (hx : x ∈ (Ω : Set E)) (v : E) (u : CkHolderSpaceOn (k + 2) α Ω F) :
    chartEvalFDerivL Ω k α x v u = fderiv ℝ u.extend x v := by
  change (chartEvalL Ω (k + 1) α x (chartFDerivL u)) v = _
  rw [chartEvalL_apply hx, chartFDerivL_apply_of_rep u u.extend_apply]

set_option maxHeartbeats 850000 in
private theorem hasFDerivAt_chartEvalL {Ω : Opens E} {α : ℝ≥0} (k : ℕ) {x : E}
    (hx : x ∈ (Ω : Set E)) :
    HasFDerivAt (chartEvalL (F := F) Ω (k + 2) α) (chartEvalFDerivL Ω k α x) x := by
  obtain ⟨r, hr, hΩ⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  have hxB : x ∈ ball x r := mem_ball_self hr
  let D : CkHolderSpaceOn (k + 2) α Ω F →L[ℝ] CkHolderSpaceOn (k + 1) α Ω (E →L[ℝ] F) := chartFDerivL
  rw [hasFDerivAt_iff_isLittleO]
  apply (IsBigO.of_bound ‖D‖ ?_).trans_isLittleO (isLittleO_pow_sub_sub x one_lt_two)
  filter_upwards [ball_mem_nhds x hr] with y hy
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y - x‖ ^ 2)]
  apply opNorm_le_bound _ (by positivity)
  intro u
  let R (z : E) := u.extend z - fderiv ℝ u.extend x z
  have hseg : segment ℝ x y ⊆ ball x r := (convex_ball x r).segment_subset hxB hy
  have hdu (z : E) (hz : z ∈ ball x r) : DifferentiableAt ℝ u.extend z :=
    (u.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds (hΩ hz))).differentiableAt
      (by exact_mod_cast (show k + 2 ≠ 0 by omega))
  have hR (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivAt R (fderiv ℝ u.extend z - fderiv ℝ u.extend x) z :=
    (hdu z (hseg hz)).hasFDerivAt.sub (fderiv ℝ u.extend x).hasFDerivAt
  have hde (z : E) (hz : z ∈ ball x r) :
      chartEvalL Ω (k + 1) α z (D u) = fderiv ℝ u.extend z :=
    (chartEvalL_apply (hΩ hz) (D u)).trans
      (chartFDerivL_apply_of_rep u u.extend_apply ⟨z, hΩ hz⟩)
  have hLip (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ R z‖ ≤ ‖y - x‖ * ‖D‖ * ‖u‖ := by
    rw [(hR z hz).fderiv, ← hde z (hseg hz), ← hde x hxB]
    let B : CkHolderSpaceOn (k + 1) α Ω (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
      chartEvalL Ω (k + 1) α z - chartEvalL Ω (k + 1) α x
    calc
      _ = ‖B (D u)‖ := rfl
      _ ≤ ‖B‖ * ‖D u‖ := B.le_opNorm _
      _ ≤ ‖z - x‖ * ‖D u‖ := mul_le_mul_of_nonneg_right
        (norm_chartEvalL_sub_le k (convex_ball x r) hΩ hxB (hseg hz)) (norm_nonneg _)
      _ ≤ ‖y - x‖ * (‖D‖ * ‖u‖) := mul_le_mul (norm_sub_le_of_mem_segment hz)
        (D.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖y - x‖ * ‖D‖ * ‖u‖ := by ring
  have hdiff : ‖R y - R x‖ ≤ (‖y - x‖ * ‖D‖ * ‖u‖) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hR z hz).differentiableAt) hLip (convex_segment x y)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc
    _ = ‖R y - R x‖ := by
      simp only [sub_apply, chartEvalL_apply_extend (hΩ hy), chartEvalL_apply_extend hx,
        chartEvalFDerivL_apply hx, R, map_sub]
      congr 1
      abel
    _ ≤ _ := hdiff
    _ = _ := by ring

set_option maxHeartbeats 850000 in
/-- Evaluation on `C^{m+2,α}` is continuously differentiable in the
operator norm through order `m` as a function of its chart point. -/
theorem contDiffOn_chartEvalL [FiniteDimensional ℝ E] (Ω : Opens E) (α : ℝ≥0) (m : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiffOn ℝ m (chartEvalL (F := F) Ω (m + 2) α) Ω := by
  induction m with
  | zero =>
    intro F _ _
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_chartEvalL (F := F) 0 hx).continuousAt.continuousWithinAt
  | succ m ih =>
    intro F _ _
    let D := chartFDerivL (E := E) (F := F) (Ω := Ω) (α := α) (k := m + 2)
    have hConst : ContDiffOn ℝ m (fun _ : E => D) Ω := contDiffOn_const
    have hComp : ContDiffOn ℝ m
        (fun x => (chartEvalL (F := E →L[ℝ] F) Ω (m + 2) α x).comp D) Ω :=
      (ih (F := E →L[ℝ] F)).clm_comp hConst
    have hD : ContDiffOn ℝ m (chartEvalFDerivL (F := F) Ω (m + 1) α) Ω := by
      refine contDiffOn_clm_apply.mpr fun v => ?_
      let P := ContinuousLinearMap.apply ℝ F v
      have hP : ContDiffOn ℝ m (fun _ : E => P) Ω := contDiffOn_const
      refine (hP.clm_comp hComp).congr fun x hx => ?_
      rfl
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn Ω.isOpen.uniqueDiffOn]
    exact ⟨by simp, _, hD, fun _ hx => (hasFDerivAt_chartEvalL (m + 1) hx).hasFDerivWithinAt⟩

end

end Schauder.Analyticity
