import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms
import Schauder.Analysis.Holder.CylinderHolderAlgebra

/-! Addition of the eight terms in the mixed localization norm. -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem mixed_dirDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : Point n → E} {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hw : DifferentiableAt ℝ w p) (e : Point n) :
    dirDeriv e (u + w) p = dirDeriv e u p + dirDeriv e w p := by
  unfold dirDeriv
  rw [(hu.hasFDerivAt.add hw.hasFDerivAt).fderiv]
  rfl

private theorem mixed_cylGradient_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : Point n → E} {p : Point n} (hu : DifferentiableAt ℝ u p) (hw : DifferentiableAt ℝ w p) :
    cylGradient (u + w) p = cylGradient u p + cylGradient w p := by
  apply PiLp.ext
  intro i
  exact mixed_dirDeriv_add hu hw _

private theorem mixed_weightedHessian_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p) (hw : ContDiffAt ℝ 2 w p) :
    weightedHessian (u + w) p = weightedHessian u p + weightedHessian w p := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let e := coordDir n j
  have hNear : dirDeriv e (u + w) =ᶠ[nhds p] dirDeriv e u + dirDeriv e w := by
    filter_upwards [hu.eventually (by norm_num), hw.eventually (by norm_num)] with q hU hW
    exact mixed_dirDeriv_add (hU.differentiableAt (by norm_num)) (hW.differentiableAt (by norm_num)) e
  have hU : DifferentiableAt ℝ (dirDeriv e u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hW : DifferentiableAt ℝ (dirDeriv e w) p :=
    ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hEq : dirDeriv (coordDir n i) (dirDeriv e (u + w)) p =
      dirDeriv (coordDir n i) (dirDeriv e u + dirDeriv e w) p :=
    congrArg (fun L : Point n →L[ℝ] E => L (coordDir n i)) hNear.fderiv_eq
  change p.1 • dirDeriv (coordDir n i) (dirDeriv e (u + w)) p =
    p.1 • dirDeriv (coordDir n i) (dirDeriv e u) p + p.1 • dirDeriv (coordDir n i) (dirDeriv e w) p
  rw [hEq, mixed_dirDeriv_add hU hW, smul_add]

set_option maxHeartbeats 1300000 in
/-- The mixed norm of the pointwise sum is bounded by the sum of the mixed
norms, with the original Euclidean pairings in the two high angular blocks. -/
theorem cylMinimalXOn_add_le (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    {zH wH : Point n → LinkSobolev A s} {z0 w0 : Point n → Vec d}
    {z1 w1 : Point n → ↥(linkDegreeOneSubspace A k)}
    {U V : Point n → LinkTensorSobolev A 1 s}
    {M N : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H J : Point n → LinkTensorSobolev A 2 s}
    (hzH : ContDiffOn ℝ 2 zH (cylinder n R)) (hwH : ContDiffOn ℝ 2 wH (cylinder n R))
    (hz0 : ContDiffOn ℝ 2 z0 (cylinder n R)) (hw0 : ContDiffOn ℝ 2 w0 (cylinder n R))
    (hz1 : ContDiffOn ℝ 2 z1 (cylinder n R)) (hw1 : ContDiffOn ℝ 2 w1 (cylinder n R)) :
    cylMinimalXOn A k α 1 (cylinder n R) (zH + wH) (z0 + w0) (z1 + w1) (U + V) (M + N) (H + J) ≤
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H +
        cylMinimalXOn A k α 1 (cylinder n R) wH w0 w1 V N J := by
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hG {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : Point n → E}
      (hu : ContDiffOn ℝ 2 u (cylinder n R)) (hw : ContDiffOn ℝ 2 w (cylinder n R)) :
      EqOn (cylGradient (u + w)) (cylGradient u + cylGradient w) (cylinder n R) := by
    intro p hp
    exact mixed_cylGradient_add ((hu.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num))
      ((hw.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num))
  have hJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : Point n → E}
      (hu : ContDiffOn ℝ 2 u (cylinder n R)) (hw : ContDiffOn ℝ 2 w (cylinder n R)) :
      EqOn (weightedHessian (u + w)) (weightedHessian u + weightedHessian w) (cylinder n R) :=
    fun _ hp => mixed_weightedHessian_add (hu.contDiffAt (hOpen.mem_nhds hp))
      (hw.contDiffAt (hOpen.mem_nhds hp))
  have hAdd {E : Type} [NormedAddCommGroup E] {u w f : Point n → E}
      (h : EqOn f (u + w) (cylinder n R)) : cylHolder α R f ≤ cylHolder α R u + cylHolder α R w := by
    rw [cylHolder_congr α R h]
    exact cylHolder_add_le α R u w
  have hQ := hAdd (u := fun p => p.1⁻¹ • zH p) (w := fun p => p.1⁻¹ • wH p)
    (f := fun p => p.1⁻¹ • (zH + wH) p) (by
      intro p hp
      exact smul_add _ _ _)
  have hGH := hAdd (u := fun p => WithLp.toLp 2 (cylGradient zH p, U p))
    (w := fun p => WithLp.toLp 2 (cylGradient wH p, V p))
    (f := fun p => WithLp.toLp 2 (cylGradient (zH + wH) p, (U + V) p)) (by
      intro p hp
      change WithLp.toLp 2 (cylGradient (zH + wH) p, (U + V) p) =
        WithLp.toLp 2 (cylGradient zH p, U p) + WithLp.toLp 2 (cylGradient wH p, V p)
      rw [hG hzH hwH hp]
      rfl)
  have hJH := hAdd
    (u := fun p => WithLp.toLp 2 (weightedHessian zH p,
      WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p))))
    (w := fun p => WithLp.toLp 2 (weightedHessian wH p,
      WithLp.toLp 2 (N p, WithLp.toLp 2 (N p, J p))))
    (f := fun p => WithLp.toLp 2 (weightedHessian (zH + wH) p,
      WithLp.toLp 2 ((M + N) p, WithLp.toLp 2 ((M + N) p, (H + J) p)))) (by
      intro p hp
      change WithLp.toLp 2 (weightedHessian (zH + wH) p,
        WithLp.toLp 2 ((M + N) p, WithLp.toLp 2 ((M + N) p, (H + J) p))) =
          WithLp.toLp 2 (weightedHessian zH p, WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p))) +
          WithLp.toLp 2 (weightedHessian wH p, WithLp.toLp 2 (N p, WithLp.toLp 2 (N p, J p)))
      rw [hJ hzH hwH hp]
      rfl)
  have hG1 := hAdd (u := rCylGradient z1) (w := rCylGradient w1)
    (f := rCylGradient (z1 + w1)) (by
      intro p hp
      unfold rCylGradient
      rw [hG hz1 hw1 hp]
      exact smul_add _ _ _)
  have hJ1 := hAdd (u := rSqCylHessian z1) (w := rSqCylHessian w1)
    (f := rSqCylHessian (z1 + w1)) (by
      intro p hp
      unfold rSqCylHessian
      rw [hJ hz1 hw1 hp]
      exact smul_add _ _ _)
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hQ hGH) hJH) (hAdd (hG hz0 hw0))) (hAdd (hJ hz0 hw0)))
      (cylHolder_add_le α R z1 w1)) hG1) hJ1).trans_eq ?_
  abel

end Schauder.Analyticity
