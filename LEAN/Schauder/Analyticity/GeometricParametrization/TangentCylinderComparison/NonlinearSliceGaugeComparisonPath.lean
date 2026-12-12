import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeSolve
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionPathIFT

/-! # A common path for comparing two normalized gauge zeros -/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped Topology ContDiff NNReal

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The affine interpolation of the two physical moment residuals at fixed trial parameters. -/
def gaugeResidualMix (M₀ M₁ : E × X → Y) (t : ℝ) (q : E × X) :=
  (1-t) • M₀ q + t • M₁ q

private theorem norm_gaugeMix_le {x y : Y} {t D : ℝ} (ht : t ∈ Ioo (-1:ℝ) 2)
    (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) : ‖(1-t) • x + t • y‖ ≤ 4*D := by
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have ha : |1-t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hb : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc
    _ ≤ 2*D + 2*D := add_le_add (mul_le_mul ha hx (norm_nonneg _) (by norm_num))
      (mul_le_mul hb hy (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Lower bound for the trial Jacobian from its preconditioned deviation from identity. -/
theorem norm_le_of_preconditioned_gaugeJacobian (L : X ≃L[ℝ] Y) (D : X →L[ℝ] Y)
    {K : ℝ} (hK : ‖L.symm.toContinuousLinearMap‖ ≤ K)
    (hnear : ‖L.symm.toContinuousLinearMap.comp D - ContinuousLinearMap.id ℝ X‖ ≤ 1/2)
    (v : X) : ‖v‖ ≤ (2*K) * ‖D v‖ := by
  let P := L.symm.toContinuousLinearMap.comp D
  have hosc : ‖P v-v‖ ≤ 1/2 * ‖v‖ :=
    ((P-ContinuousLinearMap.id ℝ X).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have hpre : ‖P v‖ ≤ K*‖D v‖ :=
    (L.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have htri := norm_sub_le (P v) (P v-v)
  rw [sub_sub_cancel] at htri
  linarith

/-- Uniform preconditioned endpoint Jacobian and center bounds on the same trial
ball give a jointly smooth path of unique zeros. The model isomorphism may
change with the base point. -/
theorem exists_gaugeZeroComparisonPath [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (M₀ M₁ : E × X → Y) {S : Set E} (hS : IsOpen S) {R K : ℝ} (hR : 0 < R)
    (L : E → X ≃L[ℝ] Y)
    (hL : ∀ e ∈ S, ‖(L e).symm.toContinuousLinearMap‖ ≤ K)
    (hsm : ∀ e ∈ S, ∀ z ∈ closedBall (0 : X) R, ContDiffAt ℝ ∞ M₀ (e,z) ∧ ContDiffAt ℝ ∞ M₁ (e,z))
    (hcent : ∀ e ∈ S, ‖(L e).symm (M₀ (e,0))‖ ≤ R/16 ∧ ‖(L e).symm (M₁ (e,0))‖ ≤ R/16)
    (hJac : ∀ e ∈ S, ∀ z ∈ closedBall (0 : X) R,
      let err (M : E × X → Y) := (L e).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => M (e,x)) z)
        - ContinuousLinearMap.id ℝ X
      ‖err M₀‖ ≤ 1/16 ∧ ‖err M₁‖ ≤ 1/16) :
    ∃ g : ℝ × E → X, ContDiffOn ℝ ∞ g (Ioo (-1:ℝ) 2 ×ˢ S) ∧
      ∀ t ∈ Ioo (-1:ℝ) 2, ∀ e ∈ S,
        g (t,e) ∈ ball (0:X) R ∧ gaugeResidualMix M₀ M₁ t (e,g (t,e)) = 0 ∧
        (∀ z ∈ closedBall (0:X) R, gaugeResidualMix M₀ M₁ t (e,z) = 0 → z=g (t,e)) ∧
        ∀ v : X, ‖v‖ ≤ (2*K) * ‖fderiv ℝ (fun z => gaugeResidualMix M₀ M₁ t (e,z)) (g (t,e)) v‖ := by
  let U := Ioo (-1:ℝ) 2 ×ˢ S
  let V := ball (0:X) R
  let C := closedBall (0:X) R
  let F (w : (ℝ × E) × X) := gaugeResidualMix M₀ M₁ w.1.1 (w.1.2,w.2)
  have hU : IsOpen U := isOpen_Ioo.prod hS
  have hpartial (e : E) (he : e ∈ S) (z : X) (hz : z ∈ C) (t : ℝ) :
      HasFDerivAt (fun x => gaugeResidualMix M₀ M₁ t (e,x))
        ((1-t) • fderiv ℝ (fun x => M₀ (e,x)) z + t • fderiv ℝ (fun x => M₁ (e,x)) z) z := by
    obtain ⟨h₀,h₁⟩ := hsm e he z hz
    have incl := hasFDerivAt_prodMk_right e z (𝕜 := ℝ)
    have d₀ := (h₀.differentiableAt (by simp)).hasFDerivAt.comp z incl
    have d₁ := (h₁.differentiableAt (by simp)).hasFDerivAt.comp z incl
    exact (d₀.differentiableAt.hasFDerivAt.const_smul (1-t)).add
      (d₁.differentiableAt.hasFDerivAt.const_smul t)
  have hbound (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) (e : E) (he : e ∈ S) (z : X) (hz : z ∈ C) :
      ‖(L e).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => gaugeResidualMix M₀ M₁ t (e,x)) z) -
        ContinuousLinearMap.id ℝ X‖ ≤ 1/2 := by
    let D₀ := fderiv ℝ (fun x => M₀ (e,x)) z
    let D₁ := fderiv ℝ (fun x => M₁ (e,x)) z
    let P := (L e).symm.toContinuousLinearMap
    let I := ContinuousLinearMap.id ℝ X
    have hr := norm_gaugeMix_le ht (hJac e he z hz).1 (hJac e he z hz).2
    change ‖P.comp _ - I‖ ≤ 1/2
    rw [(hpartial e he z hz t).fderiv]
    have hEq : P.comp ((1-t) • D₀ + t • D₁) - I =
        (1-t) • (P.comp D₀-I) + t • (P.comp D₁-I) := by
      ext v
      simp only [sub_apply,comp_apply,add_apply,smul_apply,map_add,map_smul,
        smul_sub,sub_smul,one_smul,map_sub]
      abel
    exact (hEq ▸ hr).trans (by norm_num)
  have hcenter (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) (e : E) (he : e ∈ S) :
      ‖(L e).symm (gaugeResidualMix M₀ M₁ t (e,0))‖ ≤ R/4 := by
    rw [gaugeResidualMix,map_add,map_smul,map_smul]
    exact (norm_gaugeMix_le ht (hcent e he).1 (hcent e he).2).trans (by linarith)
  have hex (p : ℝ × E) (hp : p ∈ U) : ∃ z ∈ V, F (p,z)=0 ∧ ∀ w ∈ C, F (p,w)=0 → w=z := by
    let q : ℝ≥0 := 1/2
    have hq : (q:ℝ)=1/2 := by norm_num [q]
    have hc := hcenter p.1 hp.1 p.2 hp.2
    obtain ⟨z,hz,hzero,hsz,huniq⟩ :=
      exists_unique_unitAnnulusGaugeZero_of_preconditioned_derivative
        (fun z => F (p,z)) (fun z => fderiv ℝ (fun x => F (p,x)) z) (L p.2) hR.le
        (q := q) (by norm_num [q]) (fun z hz => (hpartial p.2 hp.2 z hz p.1).differentiableAt.hasFDerivAt)
        (by rw [hq]; linarith) (fun z hz => by rw [hq]; exact hbound p.1 hp.1 p.2 hp.2 z hz)
    refine ⟨z,mem_ball_zero_iff.mpr ?_,hzero,huniq⟩
    rw [hq] at hsz
    change ‖z‖ ≤ ‖(L p.2).symm (gaugeResidualMix M₀ M₁ p.1 (p.2,0))‖ / (1-1/2) at hsz
    have hsz' := (le_div_iff₀ (show (0:ℝ) < 1-1/2 by norm_num)).mp hsz
    linarith only [hsz',hc,hR]
  classical
  let g (p : ℝ × E) := if hp : p ∈ U then (hex p hp).choose else 0
  have hg (p : ℝ × E) (hp : p ∈ U) : g p ∈ V ∧ F (p,g p)=0 ∧ ∀ w ∈ C, F (p,w)=0 → w=g p := by
    simpa only [g,dite_eq_left hp] using (hex p hp).choose_spec
  have hfd : ContDiffOn ℝ ∞ F (U ×ˢ V) := by
    intro w hw
    have hPr : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × X => (w.1.2,w.2)) w :=
      contDiffAt_fst.snd.prodMk contDiffAt_snd
    obtain ⟨h₀,h₁⟩ := hsm w.1.2 hw.1.2 w.2 (ball_subset_closedBall hw.2)
    have ht : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × X => w.1.1) w := contDiffAt_fst.fst
    exact (((contDiffAt_const.sub ht).smul (h₀.comp w hPr)).add (ht.smul (h₁.comp w hPr))).contDiffWithinAt
  have hlow (p : ℝ × E) (hp : p ∈ U) :=
    norm_le_of_preconditioned_gaugeJacobian (L p.2) _ (hL p.2 hp.2)
      (hbound p.1 hp.1 p.2 hp.2 (g p) (ball_subset_closedBall (hg p hp).1))
  refine ⟨g,contDiffOn_implicitGraph_of_unique_roots (F := F) hU isOpen_ball hfd
    (fun p hp => ⟨(hg p hp).1,(hg p hp).2.1,fun z hz => (hg p hp).2.2 z (ball_subset_closedBall hz)⟩) ?_,
    fun t ht e he => ⟨(hg (t,e) ⟨ht,he⟩).1,(hg (t,e) ⟨ht,he⟩).2.1,
      (hg (t,e) ⟨ht,he⟩).2.2,hlow (t,e) ⟨ht,he⟩⟩⟩
  intro p hp
  let D := fderiv ℝ (fun z => F (p,z)) (g p)
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).2
    intro v hv
    have h := hlow p hp v
    change ‖v‖ ≤ 2*K*‖D v‖ at h
    simpa only [hv,norm_zero,mul_zero,norm_le_zero_iff] using h
  let eL := D.toLinearMap.linearEquivOfInjective hi (L p.2).toLinearEquiv.finrank_eq
  exact ⟨eL.toContinuousLinearEquiv, rfl⟩

end

end Schauder.Analyticity
