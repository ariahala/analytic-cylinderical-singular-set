import Schauder.PDE.Heat.Hessian.HeatHessianSegmentMomentBound
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ENNReal

/-- The long-time integral of the norm of the directional heat Hessian increment.
The coefficient is the weighted unit-time third moment in the normalized directions,
multiplied by the two direction norms and the Hölder constant. -/
theorem lintegral_heatHessian_segment_increment_le_longTime
    {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (K : ℝ≥0) (A : Vec N → F) (hA_bdd : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B)
    (hA : HolderWith K α A) (x x' p q : Vec N)
    {T : ℝ} (hδ : 0 < dist x' x) (hT : dist x' x ^ (2 : ℕ) ≤ T) :
    let δ := dist x' x
    let a : ℝ := α
    let J (t : ℝ) : F := ∫ z : Vec N,
      ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x' - z) p) q -
        (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) p) q) • A z
    let u : Vec N := δ⁻¹ • (x' - x)
    let v : Vec N := ‖p‖⁻¹ • p
    let w : Vec N := ‖q‖⁻¹ • q
    let U : ℝ := ∫ z : Vec N,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) v) w‖ * ‖z‖ ^ a
    let M : ℝ := (K : ℝ) * ‖p‖ * ‖q‖ * U
    (∫⁻ t in Ioc (δ ^ (2 : ℕ)) T, ENNReal.ofReal ‖J t‖) ≤
      ENNReal.ofReal (M * (2 / (1 - a)) * δ ^ a) := by
  intro δ a J u v w U M
  change 0 < δ at hδ
  by_cases hEq : T = δ ^ (2 : ℕ)
  · simp [hEq]
  have ha₁ : a < 1 := by
    change (α : ℝ) < 1
    exact_mod_cast hα₁
  have hb : 0 < δ ^ (2 : ℕ) := pow_pos hδ _

  have normalize (y : Vec N) : ‖y‖ • (‖y‖⁻¹ • y) = y := by
    by_cases hy : ‖y‖ = 0
    · rw [norm_eq_zero.mp hy]
      simp only [smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hu : δ • u = x' - x := by
    change dist x' x • ((dist x' x)⁻¹ • (x' - x)) = x' - x
    rw [dist_eq_norm]
    exact normalize (x' - x)
  have hv : ‖p‖ • v = p := normalize p
  have hw : ‖q‖ • w = q := normalize q
  let D : Vec N → (Vec N →L[ℝ] Vec N →L[ℝ] Vec N →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1)))
  have hfactor (z : Vec N) :
      ‖D z (x' - x) p q‖ * ‖z‖ ^ a =
        (δ * ‖p‖ * ‖q‖) * (‖D z u v w‖ * ‖z‖ ^ a) := by
    calc
      _ = ‖D z (δ • u) (‖p‖ • v) (‖q‖ • w)‖ * ‖z‖ ^ a := by
        rw [hu, hv, hw]
      _ = _ := by
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (norm_nonneg p),
          Real.norm_of_nonneg (norm_nonneg q)] <;> ring
  have hmoment :
      (∫ z : Vec N, ‖D z (x' - x) p q‖ * ‖z‖ ^ a) =
        (δ * ‖p‖ * ‖q‖) * U := by
    calc
      _ = ∫ z : Vec N, (δ * ‖p‖ * ‖q‖) * (‖D z u v w‖ * ‖z‖ ^ a) :=
        integral_congr_ae (Eventually.of_forall hfactor)
      _ = _ := by
        change (∫ z : Vec N, (δ * ‖p‖ * ‖q‖) * (‖D z u v w‖ * ‖z‖ ^ a)) =
          (δ * ‖p‖ * ‖q‖) * (∫ z : Vec N, ‖D z u v w‖ * ‖z‖ ^ a)
        rw [integral_const_mul]
  have hU : 0 ≤ U := by
    exact integral_nonneg fun z =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg p)) (norm_nonneg q)) hU

  let g (t : ℝ) : ℝ := M * (δ * t ^ ((a - 3) / 2))
  have hmajor (t : ℝ) (ht : δ ^ (2 : ℕ) < t) : ‖J t‖ ≤ g t := by
    have h := norm_heatHessian_segment_increment_le_unitThirdMoment
      (hb.trans ht) α hα hα₁ K A hA_bdd hA x x' p q
    change ‖J t‖ ≤ (K : ℝ) * t ^ ((a - 3) / 2) *
      (∫ z : Vec N, ‖D z (x' - x) p q‖ * ‖z‖ ^ a) at h
    rw [hmoment] at h
    calc
      _ ≤ _ := h
      _ = g t := by
        dsimp only [g, M]
        ring

  let s : Set ℝ := Ioc (δ ^ (2 : ℕ)) T
  let l : Set ℝ := Ioi (δ ^ (2 : ℕ))
  have hs : MeasurableSet s := measurableSet_Ioc
  have hl : MeasurableSet l := measurableSet_Ioi
  have hsl : s ⊆ l := fun _ ht => ht.1
  have hscale : δ * (∫ t in l, t ^ ((a - 3) / 2)) = (2 / (1 - a)) * δ ^ a :=
    heat_long_scale_integral ha₁ hδ
  have htail : Integrable (fun t : ℝ => t ^ ((a - 3) / 2)) (volume.restrict l) := by
    by_contra hn
    rw [integral_undef hn, mul_zero] at hscale
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) (sub_pos.mpr ha₁))
      (Real.rpow_pos_of_pos hδ a))) hscale.symm
  have hg : Integrable g (volume.restrict l) := (htail.const_mul δ).const_mul M
  have hgn : 0 ≤ᵐ[volume.restrict l] g := by
    filter_upwards [ae_restrict_mem hl] with t ht
    exact mul_nonneg hM (mul_nonneg hδ.le (Real.rpow_nonneg (hb.trans ht).le _))

  calc
    (∫⁻ t in s, ENNReal.ofReal ‖J t‖) ≤ ∫⁻ t in s, ENNReal.ofReal (g t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with t ht
      exact ENNReal.ofReal_le_ofReal (hmajor t (hsl ht))
    _ ≤ ∫⁻ t in l, ENNReal.ofReal (g t) :=
      lintegral_mono' (Measure.restrict_mono hsl le_rfl) le_rfl
    _ = ENNReal.ofReal (∫ t in l, g t) :=
      (ofReal_integral_eq_lintegral_ofReal hg hgn).symm
    _ = ENNReal.ofReal (M * (2 / (1 - a)) * δ ^ a) := by
      simp only [g, integral_const_mul, hscale, mul_assoc]

end Schauder
