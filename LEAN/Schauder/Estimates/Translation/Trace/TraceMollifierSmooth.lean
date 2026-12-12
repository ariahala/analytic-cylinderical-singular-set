import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Schauder.Estimates.Translation.Trace.TraceMollifier

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory
open scoped Convolution

noncomputable section

variable {n : ℕ}

/-- The normalized trace kernel rescaled by the radial coordinate. -/
def traceMollifyKernel (φ : ContDiffBump (0 : Vec n)) (r : ℝ) (x : Vec n) : ℝ :=
  (r ^ Module.finrank ℝ (Vec n))⁻¹ * φ.normed volume (r⁻¹ • x)

/-- At positive radius, trace mollification is convolution with the rescaled kernel. -/
theorem traceMollify_eq_convolution (φ : ContDiffBump (0 : Vec n))
    (F : Vec n → E) {r : ℝ} (hr : 0 < r) (y : Vec n) :
    traceMollify φ F (r, y) =
      (traceMollifyKernel φ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y := by
  let g (x : Vec n) : E := traceMollifyKernel φ r x • F (y - x)
  have hpow : r ^ Module.finrank ℝ (Vec n) ≠ 0 := pow_ne_zero _ hr.ne'
  have hrescale : (∫ ζ : Vec n, g (r • ζ)) =
      (r ^ Module.finrank ℝ (Vec n))⁻¹ • ∫ x : Vec n, g x :=
    Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec n)) g r (hR := hr.le)
  calc
    traceMollify φ F (r, y) =
        r ^ Module.finrank ℝ (Vec n) • ∫ ζ : Vec n, g (r • ζ) := by
      rw [← integral_smul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun ζ => ?_
      change φ.normed volume ζ • F (y - r • ζ) =
        r ^ Module.finrank ℝ (Vec n) • g (r • ζ)
      have hcancel : r⁻¹ • (r • ζ) = ζ := by
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      dsimp only [g, traceMollifyKernel]
      rw [hcancel, smul_smul, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
    _ = r ^ Module.finrank ℝ (Vec n) •
        ((r ^ Module.finrank ℝ (Vec n))⁻¹ • ∫ x : Vec n, g x) :=
      congrArg (fun v : E => r ^ Module.finrank ℝ (Vec n) • v) hrescale
    _ = ∫ x : Vec n, g x := by
      rw [smul_smul, mul_inv_cancel₀ hpow, one_smul]
    _ = _ := rfl

private theorem traceMollifyKernel_eq_zero_of_not_mem_closedBall
    (φ : ContDiffBump (0 : Vec n)) (hφ : φ.rOut ≤ 1)
    (r : ℝ) (x : Vec n) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∉ Metric.closedBall (0 : Vec n) 1) :
    traceMollifyKernel φ r x = 0 := by
  have hzero : φ.normed volume (r⁻¹ • x) = 0 := by
    by_contra hne
    have hmem : r⁻¹ • x ∈ Function.support (φ.normed volume) :=
      Function.mem_support.mpr hne
    rw [φ.support_normed_eq] at hmem
    have hnorm : ‖r⁻¹ • x‖ < φ.rOut := by
      simpa only [Metric.mem_ball, dist_zero_right] using hmem
    have hcancel : r • (r⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul]
    have hxnorm : ‖x‖ ≤ 1 := calc
      ‖x‖ = ‖r • (r⁻¹ • x)‖ := congrArg (fun z : Vec n => ‖z‖) hcancel.symm
      _ = r * ‖r⁻¹ • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hnorm.le.trans hφ) hr.1.le
      _ ≤ 1 := by simpa only [mul_one] using hr.2.le
    exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using hxnorm)
  simp only [traceMollifyKernel, hzero, mul_zero]

private theorem traceMollifyKernel_contDiffOn (φ : ContDiffBump (0 : Vec n)) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (fun q : ℝ × Vec n => traceMollifyKernel φ q.1 q.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n))) := by
  let s : Set (ℝ × Vec n) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hfst : ContDiffOn ℝ (↑(⊤ : ENat)) (fun q : ℝ × Vec n => q.1) s :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ (↑(⊤ : ENat)) (fun q : ℝ × Vec n => q.2) s :=
    contDiff_snd.contDiffOn
  have hne (q : ℝ × Vec n) (hq : q ∈ s) : q.1 ≠ 0 := by
    have hpos : 0 < q.1 := hq.1.1
    exact hpos.ne'
  have hinv : ContDiffOn ℝ (↑(⊤ : ENat)) (fun q : ℝ × Vec n => q.1⁻¹) s :=
    hfst.inv hne
  have hscale : ContDiffOn ℝ (↑(⊤ : ENat))
      (fun q : ℝ × Vec n => (q.1 ^ Module.finrank ℝ (Vec n))⁻¹) s :=
    (hfst.pow _).inv fun q hq => pow_ne_zero _ (hne q hq)
  have hbump : ContDiff ℝ (↑(⊤ : ENat)) (φ.normed (volume : Measure (Vec n))) := by
    apply contDiff_infty.mpr
    intro m
    exact φ.contDiff_normed
  exact hscale.mul (hbump.comp_contDiffOn (hinv.smul hsnd))

/-- A continuous trace becomes jointly smooth at positive radii below one. -/
theorem traceMollify_contDiffOn (φ : ContDiffBump (0 : Vec n)) (hφ : φ.rOut ≤ 1)
    {F : Vec n → E} (hF : Continuous F) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (traceMollify φ F)
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n))) := by
  have hFloc : LocallyIntegrable F (volume : Measure (Vec n)) := by
    apply Continuous.locallyIntegrable
    exact hF
  have hconv := contDiffOn_convolution_left_with_param
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (μ := (volume : Measure (Vec n)))
    (n := (⊤ : ENat)) (g := traceMollifyKernel φ)
    isOpen_Ioo (isCompact_closedBall (0 : Vec n) 1)
    (traceMollifyKernel_eq_zero_of_not_mem_closedBall φ hφ)
    hFloc (traceMollifyKernel_contDiffOn φ)
  refine hconv.congr ?_
  rintro ⟨r, y⟩ h
  exact traceMollify_eq_convolution φ F h.1.1 y

end

end Schauder
