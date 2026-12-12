import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Mathlib.Analysis.Calculus.MeanValue

/-! # Zeroth-order control from the cylinder gradient -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded cylinder gradient gives a finite Hölder norm of the field
itself whenever the exponent is at most one. A pointwise radial trace of
that field is then approached uniformly on the whole spine ball. -/
theorem cylHolder_lt_top_and_tendstoUniformlyOn_of_cylGradient
    {α : ℝ≥0} {R : ℝ} {u : Point n → E} {t : Vec n → E}
    (hR : 0 < R) (hα : α ≤ 1) (hu : ContDiffOn ℝ 1 u (cylinder n R))
    (hGrad : cylSup R (cylGradient u) < ⊤)
    (ht : ∀ y ∈ ball 0 R, Tendsto (fun r => u (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t y))) :
    cylHolder α R u < ⊤ ∧
      TendstoUniformlyOn (fun r y => u (r, y)) t (𝓝[Ioo 0 R] 0) (ball 0 R) := by
  let D := cylinder n R
  let L := gradientToFDeriv n E
  let C := ‖L‖ * (cylSup R (cylGradient u)).toReal
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg L) ENNReal.toReal_nonneg
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hConv : Convex ℝ D := (convex_Ioo _ _).prod (convex_ball _ _)
  have hDiff (p : Point n) (hp : p ∈ D) : DifferentiableAt ℝ u p :=
    (hu.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hDeriv (p : Point n) (hp : p ∈ D) : ‖fderiv ℝ u p‖ ≤ C := by
    rw [← gradientToFDeriv_cylGradient u p]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hGrad hp) (norm_nonneg L))
  have hLip (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) :
      ‖u p - u q‖ ≤ C * ‖p - q‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hDeriv hConv hq hp
  have hNorm (p : Point n) (hp : p ∈ D) : ‖p‖ ≤ R := by
    have hr : 0 < p.1 := hp.1.1
    have hy : ‖p.2‖ < R := by simpa only [mem_ball, dist_zero_right] using hp.2
    rw [Prod.norm_def, Real.norm_of_nonneg hr.le, max_le_iff]
    exact ⟨hp.1.2.le, hy.le⟩
  have hDiam (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) : ‖p - q‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith only [hNorm p hp, hNorm q hq])
  constructor
  · let p₀ : Point n := (R / 2, 0)
    have hp₀ : p₀ ∈ D := ⟨⟨half_pos hR, half_lt_self hR⟩, mem_ball_self hR⟩
    let M₀ : ℝ := ‖u p₀‖ + C * (2 * R)
    let M₁ : ℝ := C * (2 * R) ^ (1 - (α : ℝ))
    have hα' : (α : ℝ) ≤ 1 := hα
    have hSize (p : Point n) (hp : p ∈ D) : ‖u p‖ ≤ M₀ := by
      have h := (hLip p p₀ hp hp₀).trans (mul_le_mul_of_nonneg_left (hDiam p p₀ hp hp₀) hC)
      calc
        ‖u p‖ = ‖u p - u p₀ + u p₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖u p - u p₀‖ + ‖u p₀‖ := norm_add_le _ _
        _ ≤ M₀ := by dsimp only [M₀]; linarith only [h]
    have hHolder (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) :
        ‖u p - u q‖ ≤ M₁ * jointDist p q ^ (α : ℝ) := by
      let a := ‖p - q‖
      have ha : 0 ≤ a := norm_nonneg _
      have haJ : a ≤ jointDist p q := by
        dsimp only [a, jointDist]
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _))
      have hPower : a ≤ (2 * R) ^ (1 - (α : ℝ)) * a ^ (α : ℝ) := by
        rcases eq_or_lt_of_le ha with he | hpos
        · rw [← he]
          exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg le_rfl _)
        · calc
            a = a ^ (1 - (α : ℝ)) * a ^ (α : ℝ) := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            _ ≤ (2 * R) ^ (1 - (α : ℝ)) * a ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ha (hDiam p q hp hq) (sub_nonneg.mpr hα'))
                (Real.rpow_nonneg ha _)
      calc
        ‖u p - u q‖ ≤ C * a := hLip p q hp hq
        _ ≤ C * ((2 * R) ^ (1 - (α : ℝ)) * a ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hPower hC
        _ = M₁ * a ^ (α : ℝ) := (mul_assoc _ _ _).symm
        _ ≤ M₁ * jointDist p q ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha haJ α.coe_nonneg)
            (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
    refine (cylHolder_le_of_pointwise α R u M₀.toNNReal M₁.toNNReal
      (fun p hp => (hSize p hp).trans (Real.le_coe_toNNReal _)) ?_).trans_lt ENNReal.coe_lt_top
    intro p hp q hq
    exact (hHolder p q hp hq).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  · have : (𝓝[Ioo (0 : ℝ) R] 0).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hR.ne]
      exact ⟨le_rfl, hR.le⟩
    have hTraceBound (r : ℝ) (hr : r ∈ Ioo 0 R) (y : Vec n) (hy : y ∈ ball 0 R) :
        ‖u (r, y) - t y‖ ≤ C * r := by
      have hContinuous : ContinuousAt (fun s : ℝ => C * |r - s|) 0 :=
        (continuous_const.mul (continuous_const.sub continuous_id).abs).continuousAt
      have hRight : Tendsto (fun s : ℝ => C * |r - s|) (𝓝[Ioo 0 R] 0) (𝓝 (C * r)) := by
        simpa only [sub_zero, abs_of_pos hr.1] using hContinuous.tendsto.mono_left
          (show 𝓝[Ioo (0 : ℝ) R] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (ht y hy)).norm) hRight ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        Real.norm_eq_abs, max_eq_left (abs_nonneg (r - s))] using
        hLip (r, y) (s, y) ⟨hr, hy⟩ ⟨hs, hy⟩
    have hRadius : Tendsto (fun r : ℝ => r) (𝓝[Ioo (0 : ℝ) R] 0) (𝓝 0) :=
      nhdsWithin_le_nhds
    have hSmall : Tendsto (fun r : ℝ => C * r) (𝓝[Ioo (0 : ℝ) R] 0) (𝓝 0) := by
      simpa only [mul_zero] using hRadius.const_mul C
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hSmall.eventually (gt_mem_nhds hε)] with r hr hsmall y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact (hTraceBound r hr y hy).trans_lt hsmall

end Schauder.Analyticity
