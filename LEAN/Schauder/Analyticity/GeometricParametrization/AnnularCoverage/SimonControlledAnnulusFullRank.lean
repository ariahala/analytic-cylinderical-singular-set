import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessRescaledGraph
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall

/-! # Full rank under small first jets on the controlled annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

/-- An operator-norm perturbation loses at most its error in a lower norm bound. -/
theorem lower_norm_bound_of_norm_sub_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T P : X →L[ℝ] Y) {m e : ℝ} (hT : ∀ v, m * ‖v‖ ≤ ‖T v‖)
    (hError : ‖P - T‖ ≤ e) (v : X) : (m - e) * ‖v‖ ≤ ‖P v‖ := by
  have hPerturb : ‖(P - T) v‖ ≤ e * ‖v‖ :=
    ((P - T).le_opNorm v).trans (mul_le_mul_of_nonneg_right hError (norm_nonneg _))
  have hSum : T v = P v - (P - T) v := by rw [sub_apply, sub_sub_cancel]
  have hTri : ‖T v‖ ≤ ‖P v‖ + ‖(P - T) v‖ := hSum ▸ norm_sub_le _ _
  rw [sub_mul]
  linarith only [hT v, hPerturb, hTri]

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

local instance annularChartContinuousSMul : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := by
  let _ : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  exact Prod.continuousSMul

local instance annularTargetContinuousSMul : ContinuousSMul ℝ (Vec d × Vec n) :=
  Prod.continuousSMul

private theorem norm_fderiv_transverseAnnularError_le
    {u : Vec l → Vec d} {w : ℝ × Vec l × Vec n → Vec d} {p : ℝ × Vec l × Vec n}
    (hu : DifferentiableAt ℝ u p.2.1) (hw : DifferentiableAt ℝ w p) :
    ‖fderiv ℝ (fun q : ℝ × Vec l × Vec n => q.1 • u q.2.1 + w q) p‖ ≤
      ‖u p.2.1‖ + ‖p.1‖ * ‖fderiv ℝ u p.2.1‖ + ‖fderiv ℝ w p‖ := by
  let P := (ContinuousLinearMap.fst ℝ (Vec l) (Vec n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec l × Vec n))
  have hU : HasFDerivAt (fun q : ℝ × Vec l × Vec n => u q.2.1)
      ((fderiv ℝ u p.2.1).comp P) p := hu.hasFDerivAt.comp p P.hasFDerivAt
  have hRadial : HasFDerivAt (fun q : ℝ × Vec l × Vec n => q.1)
      (ContinuousLinearMap.fst ℝ ℝ (Vec l × Vec n)) p := hasFDerivAt_fst
  let J := p.1 • (fderiv ℝ u p.2.1).comp P +
    (ContinuousLinearMap.fst ℝ ℝ (Vec l × Vec n)).smulRight (u p.2.1) + fderiv ℝ w p
  have hField : HasFDerivAt (fun q : ℝ × Vec l × Vec n => q.1 • u q.2.1 + w q) J p :=
    (hRadial.smul hU).add hw.hasFDerivAt
  rw [hField.fderiv]
  apply J.opNorm_le_bound (by positivity)
  intro v
  have hP : ‖P v‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hAngular : ‖p.1 • (fderiv ℝ u p.2.1) (P v)‖ ≤ ‖p.1‖ * (‖fderiv ℝ u p.2.1‖ * ‖v‖) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ u p.2.1).le_opNorm (P v)).trans
      (mul_le_mul_of_nonneg_left hP (norm_nonneg _))) (norm_nonneg _)
  have hRadius : ‖v.1 • u p.2.1‖ ≤ ‖u p.2.1‖ * ‖v‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)
  change ‖p.1 • (fderiv ℝ u p.2.1) (P v) + v.1 • u p.2.1 + (fderiv ℝ w p) v‖ ≤ _
  calc
    _ ≤ ‖p.1 • (fderiv ℝ u p.2.1) (P v)‖ + ‖v.1 • u p.2.1‖ + ‖(fderiv ℝ w p) v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖p.1‖ * (‖fderiv ℝ u p.2.1‖ * ‖v‖) + ‖u p.2.1‖ * ‖v‖ + ‖fderiv ℝ w p‖ * ‖v‖ :=
      add_le_add (add_le_add hAngular hRadius) ((fderiv ℝ w p).le_opNorm v)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- At each controlled chart point a small link-direction correction and a
small witness height first jet preserve the quantitative reference rank. -/
theorem RescaledSimonAnnulus.controlled_chart_fullRank_of_firstJet_small
    {v : SmoothNormalSection A} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
    {W : Set (ℝ × Γ × Vec n)} {w : ℝ × Γ × Vec n → Vec d}
    (h : RescaledSimonAnnulus A (linkDirection v.val) S Reg ρ E W w)
    (hSphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin (annularChartCover A).count) {p : ℝ × Vec l × Vec n}
    (hpLo : 1 / 3 < p.1) (hpHi : p.1 < 3)
    (hpAngle : p.2.1 ∈ closedBall ((annularChartCover A).center i) ((annularChartCover A).radius i))
    (hpAxial : ‖p.2.2‖ < 3) {η m : ℝ}
    (hCorrection : let C := annularChartCover A
      let a (q : Vec l) := linkDirection v.val (A.param (C.index i) q) - (A.param (C.index i) q).val
      ‖a p.2.1‖ ≤ η ∧ ‖fderiv ℝ a p.2.1‖ ≤ η)
    (hReference : let C := annularChartCover A
      let B (q : ℝ × Vec l × Vec n) := (q.1 • (A.param (C.index i) q.2.1).val, q.2.2)
      ∀ u, m * ‖u‖ ≤ ‖(fderiv ℝ B p) u‖)
    (hSmall : 4 * η + E < m) :
    let C := annularChartCover A
    let F (q : ℝ × Vec l × Vec n) := rescaledSimonGraph (linkDirection v.val) w
      (q.1, A.param (C.index i) q.2.1, q.2.2)
    Function.Injective (fderiv ℝ F p) ∧
      ∀ u, (m - (4 * η + E)) * ‖u‖ ≤ ‖(fderiv ℝ F p) u‖ := by
  intro C F
  let a (q : Vec l) := linkDirection v.val (A.param (C.index i) q) - (A.param (C.index i) q).val
  let g (q : ℝ × Vec l × Vec n) := w (q.1, A.param (C.index i) q.2.1, q.2.2)
  let U (q : ℝ × Vec l × Vec n) := q.1 • a q.2.1 + g q
  let B (q : ℝ × Vec l × Vec n) := (q.1 • (A.param (C.index i) q.2.1).val, q.2.2)
  have hpSource : p.2.1 ∈ (A.param (C.index i)).source := (C.good i).2
    (closedBall_subset_closedBall (by linarith only [(C.good i).1]) hpAngle)
  have hNear := (A.param (C.index i)).open_source.mem_nhds hpSource
  have haAt : DifferentiableAt ℝ a p.2.1 :=
    ((contDiffOn_linkDirection_sub v hSphere (C.index i)).contDiffAt hNear).differentiableAt (by simp)
  have hW := h.mem_of_unit_bounds (a := A.param (C.index i) p.2.1) hpLo hpHi hpAxial.le
  have hgAt : DifferentiableAt ℝ g p :=
    (h.chart_contDiffAt (C.index i) hpSource hW).differentiableAt (by simp)
  have hBθ : DifferentiableAt ℝ (fun t => (A.param (C.index i) t).val) p.2.1 :=
    ((A.smooth_param (C.index i) 1).contDiffAt hNear).differentiableAt (by norm_num)
  have hProj : DifferentiableAt ℝ (fun q : ℝ × Vec l × Vec n => q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hAx : DifferentiableAt ℝ (fun q : ℝ × Vec l × Vec n => q.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hBAt : DifferentiableAt ℝ B p := (differentiableAt_fst.smul (hBθ.comp p hProj)).prodMk hAx
  have hUAt : DifferentiableAt ℝ U p := (differentiableAt_fst.smul (haAt.comp p hProj)).add hgAt
  have hFormula : F = fun q => B q + (U q, 0) := by
    funext q
    apply Prod.ext
    · change q.1 • linkDirection v.val (A.param (C.index i) q.2.1) + g q =
        q.1 • (A.param (C.index i) q.2.1).val + (q.1 • a q.2.1 + g q)
      simp only [a, smul_sub]
      abel
    · exact (add_zero _).symm
  have hDeriv : fderiv ℝ F p = fderiv ℝ B p + (fderiv ℝ U p).prod 0 := by
    rw [hFormula]
    have hPair : HasFDerivAt (fun q => (U q, (0 : Vec n))) ((fderiv ℝ U p).prod 0) p :=
      hUAt.hasFDerivAt.prodMk (hasFDerivAt_const (0 : Vec n) p)
    have hSum : HasFDerivAt (fun q => B q + (U q, (0 : Vec n)))
        (fderiv ℝ B p + (fderiv ℝ U p).prod 0) p := hBAt.hasFDerivAt.add hPair
    exact hSum.fderiv
  have hUNorm : ‖fderiv ℝ U p‖ ≤ 4 * η + E := by
    have hJet := (h.chart_bound i p hpLo hpHi hpAngle hpAxial).2
    have hRadial : ‖p.1‖ ≤ 3 := by
      rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hpLo.le)]
      exact hpHi.le
    calc
      _ ≤ ‖a p.2.1‖ + ‖p.1‖ * ‖fderiv ℝ a p.2.1‖ + ‖fderiv ℝ g p‖ :=
        norm_fderiv_transverseAnnularError_le haAt hgAt
      _ ≤ η + 3 * η + E := add_le_add (add_le_add hCorrection.1
        (mul_le_mul hRadial hCorrection.2 (norm_nonneg _) (by norm_num))) hJet
      _ = _ := by ring
  have hError : ‖fderiv ℝ F p - fderiv ℝ B p‖ ≤ 4 * η + E := by
    rw [hDeriv, add_sub_cancel_left]
    refine ((fderiv ℝ U p).prod (0 : (ℝ × Vec l × Vec n) →L[ℝ] Vec n)).opNorm_le_bound
      (by linarith only [norm_nonneg (fderiv ℝ U p), hUNorm]) ?_
    intro u
    change ‖((fderiv ℝ U p) u, (0 : Vec n))‖ ≤ (4 * η + E) * ‖u‖
    simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using
      ((fderiv ℝ U p).le_opNorm u).trans (mul_le_mul_of_nonneg_right hUNorm (norm_nonneg _))
  have hLower := lower_norm_bound_of_norm_sub_le (fderiv ℝ B p) (fderiv ℝ F p) hReference hError
  refine ⟨?_, hLower⟩
  apply (injective_iff_map_eq_zero (fderiv ℝ F p)).mpr
  intro u hu
  have h := hLower u
  rw [hu, norm_zero] at h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (sub_pos.mpr hSmall))

end Schauder.Analyticity
