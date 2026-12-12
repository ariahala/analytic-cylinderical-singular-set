import Schauder.PDE.Heat.Hessian.HeatHessianSegmentIntegral
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalRecenter
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped NNReal

variable {N : ℕ}

private theorem segmentMoment_gaussian_smooth :
    ContDiff ℝ 3 (heatGaussian : Vec N → ℝ) := by
  have hsq : ContDiff ℝ 3 (fun z : Vec N => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 3 (fun z : Vec N => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  exact Real.contDiff_exp.comp harg

private theorem segmentMoment_unit_eq :
    (heatKernel 1 : Vec N → ℝ) =
      fun z => (∫ y : Vec N, heatGaussian y)⁻¹ • heatGaussian z := by
  funext z
  simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul,
    smul_eq_mul]

private theorem segmentMoment_kernel_smooth {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 3 (heatKernel t : Vec N → ℝ) := by
  have hunit : ContDiff ℝ 3 (heatKernel 1 : Vec N → ℝ) := by
    rw [segmentMoment_unit_eq]
    simp only [smul_eq_mul]
    exact contDiff_const.mul segmentMoment_gaussian_smooth
  let L : Vec N →L[ℝ] Vec N := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec N)
  have heq : (heatKernel t : Vec N → ℝ) =
      fun z => ((Real.sqrt t) ^ Module.finrank ℝ (Vec N))⁻¹ * heatKernel 1 (L z) := by
    funext z
    exact heatKernel_eq_inv_sqrt_pow_mul_unit ht z
  rw [heq]
  exact contDiff_const.mul (hunit.comp L.contDiff)

private theorem segmentMoment_fderiv_eval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec N → Vec N →L[ℝ] F}
    (hf : Differentiable ℝ f) (z u v : Vec N) :
    fderiv ℝ (fun y => f y v) z u = fderiv ℝ f z u v := by
  have hv : HasFDerivAt (fun _ : Vec N => v) (0 : Vec N →L[ℝ] Vec N) z := by
    apply hasFDerivAt_const
  have h := ((hf z).hasFDerivAt.clm_apply hv).fderiv
  simpa using congrArg (fun D : Vec N →L[ℝ] F => D u) h

private theorem segmentMoment_fderiv_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ℝ) {f : Vec N → F} (hf : Differentiable ℝ f) :
    fderiv ℝ (fun z => c • f z) = fun z => c • fderiv ℝ f z := by
  funext z
  exact ((hf z).hasFDerivAt.const_smul c).fderiv

/-- At positive time the directional third derivative of the heat kernel has finite
absolute moments of every nonnegative order. -/
theorem integrable_norm_heatKernel_third_directional_mul_rpow {t : ℝ} (ht : 0 < t)
    (α : ℝ≥0) (d p q : Vec N) :
    Integrable (fun z : Vec N =>
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) z) d) p q‖ *
        ‖z‖ ^ (α : ℝ)) := by
  rcases subsingleton_or_nontrivial (Vec N) with h | h
  · letI := h
    rw [Subsingleton.elim q (0 : Vec N)]
    simp only [map_zero, norm_zero, zero_mul]
    exact integrable_zero (Vec N) ℝ (volume : Measure (Vec N))
  · letI := h
    let G : Vec N → ℝ := heatGaussian
    let c : ℝ := (∫ y : Vec N, heatGaussian y)⁻¹
    let g : Vec N → ℝ := fun z =>
      fderiv ℝ (fun y : Vec N =>
        fderiv ℝ (fun w : Vec N => fderiv ℝ G w q) y p) z d
    let κ (s : ℝ) (z : Vec N) : ℝ :=
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel s))) z) d) p q
    have hG : ContDiff ℝ 3 G := segmentMoment_gaussian_smooth
    have h₁ : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := h₁.fderiv_right (by norm_num)
    have hd₁ := h₁.differentiable (by norm_num)
    have hd₂ := h₂.differentiable (by norm_num)
    have hg (z : Vec N) : g z = ((fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z d) p) q := by
      have heq :
          (fun y : Vec N => fderiv ℝ (fun w : Vec N => fderiv ℝ G w q) y p) =
            fun y => fderiv ℝ (fderiv ℝ G) y p q := by
        funext y
        exact segmentMoment_fderiv_eval hd₁ y p q
      have hp : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ G) y p) :=
        hd₂.clm_apply (differentiable_const p)
      dsimp only [g]
      rw [heq, segmentMoment_fderiv_eval hp z d q, segmentMoment_fderiv_eval hd₂ z d p]
    have hκ (z : Vec N) : κ 1 z = c * g z := by
      have hs₁ := segmentMoment_fderiv_smul c (hG.differentiable (by norm_num))
      have hs₂ := segmentMoment_fderiv_smul c hd₁
      have hs₃ := segmentMoment_fderiv_smul c hd₂
      dsimp only [κ]
      rw [segmentMoment_unit_eq]
      change ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y : Vec N => c • G y))) z d) p) q =
        c * g z
      rw [hs₁, hs₂, hs₃, hg]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    let m : Vec N → ℝ := fun z => ‖κ 1 z‖ * ‖z‖ ^ (α : ℝ)
    have hunit : Integrable m := by
      have hi : Integrable (fun z : Vec N => g z * ‖z‖ ^ (α : ℝ)) :=
        integrable_heatGaussian_third_moment (s := (α : ℝ)) α.coe_nonneg q p d
      have heq (z : Vec N) :
          m z = ‖c‖ * ‖g z * ‖z‖ ^ (α : ℝ)‖ := by
        dsimp only [m]
        rw [hκ, norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          mul_assoc]
      have hm_eq : m = fun z => ‖c‖ * ‖g z * ‖z‖ ^ (α : ℝ)‖ := funext heq
      rw [hm_eq]
      exact hi.norm.const_mul ‖c‖
    let r : ℝ := (Real.sqrt t)⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 ht)
    have hscaled : Integrable (fun z : Vec N => m (r • z)) := by
      first
      | exact (integrable_comp_smul (μ := (volume : Measure (Vec N))) m hr.ne').2 hunit
      | exact (integrable_comp_smul_iff (μ := (volume : Measure (Vec N))) m hr.ne').2 hunit
      | exact (integrable_comp_smul_iff (μ := (volume : Measure (Vec N)))
          (f := m) hr.ne').2 hunit
      | exact hunit.comp_smul hr.ne'
      | rw [integrable_comp_smul_iff] <;> assumption
    have hdilation (z : Vec N) : κ t z = (r ^ N * r ^ 3) * κ 1 (r • z) :=
      heatKernel_third_fderiv_apply_eq_dilation ht z d p q
    have hw (z : Vec N) :
        ‖r • z‖ ^ (α : ℝ) = r ^ (α : ℝ) * ‖z‖ ^ (α : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg z)]
    have hweight : r ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have heq (z : Vec N) :
        ‖κ t z‖ * ‖z‖ ^ (α : ℝ) =
          (‖r ^ N * r ^ 3‖ / r ^ (α : ℝ)) * m (r • z) := by
      rw [hdilation, norm_mul]
      dsimp only [m]
      rw [hw]
      field_simp [hweight] <;> ring
    have hm_eq : (fun z : Vec N => ‖κ t z‖ * ‖z‖ ^ (α : ℝ)) =
        fun z => (‖r ^ N * r ^ 3‖ / r ^ (α : ℝ)) * m (r • z) := funext heq
    change Integrable (fun z : Vec N => ‖κ t z‖ * ‖z‖ ^ (α : ℝ))
    rw [hm_eq]
    exact hscaled.const_mul _

private theorem segmentMoment_reflect (b : Vec N) {f : Vec N → ℝ}
    (hf : Integrable f) :
    Integrable (fun z => f (b - z)) ∧
      (∫ z : Vec N, f (b - z)) = ∫ z : Vec N, f z := by
  have hpres : MeasurePreserving (fun z : Vec N => b - z) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure (Vec N)) b).comp
        (measurePreserving_neg (volume : Measure (Vec N)))
  have hm : Integrable f (Measure.map (fun z : Vec N => b - z) volume) := by
    rwa [hpres.map_eq]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hpres.measurable.aemeasurable).1 hm,
    ?_⟩
  have heq := integral_map hpres.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hpres.map_eq] at heq
  exact heq.symm

private theorem segmentMoment_centered_bound {t : ℝ} (ht : 0 < t)
    (α : ℝ≥0) {K : ℝ≥0} (b d p q : Vec N) (B : Vec N → ℝ)
    (hB : Continuous B) (hB_bdd : ∃ M : ℝ, ∀ z, ‖B z‖ ≤ M)
    (hB_le : ∀ u v, ‖B u - B v‖ ≤ (K : ℝ) * ‖u - v‖ ^ (α : ℝ))
    (hκc : Continuous (fun z : Vec N =>
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) z d) p) q)) :
    let L : Vec N → Vec N →L[ℝ] ℝ :=
      fun z => (fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) z d) p
    let line : Vec N → ℝ := fun z => L (b - z) q * B z
    let moment : Vec N → ℝ := fun z => ‖L z q‖ * ‖z‖ ^ (α : ℝ)
    ‖∫ z : Vec N, line z‖ ≤ (K : ℝ) * (∫ z : Vec N, moment z) := by
  intro L line moment
  let κ : Vec N → ℝ := fun z => L z q
  have hκ : Continuous κ := hκc
  let A : Vec N → Vec N := fun z => B z • q
  have hA : Continuous A := hB.smul continuous_const
  obtain ⟨M, hM⟩ := hB_bdd
  have hA_bdd : ∃ M' : ℝ, ∀ z, ‖A z‖ ≤ M' := by
    refine ⟨M * ‖q‖, fun z => ?_⟩
    change ‖B z • q‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg q)
  let centered : Vec N → ℝ := fun z => κ (b - z) * (B z - B b)
  have hcancel : (∫ z : Vec N, L (b - z) (A z)) =
      ∫ z : Vec N, L (b - z) (A z - A b) :=
    integral_heatKernel_third_directional_convolution_eq_centered ht b d p A hA hA_bdd
  have hunc (z : Vec N) : L (b - z) (A z) = line z := by
    change L (b - z) (B z • q) = L (b - z) q * B z
    rw [map_smul, smul_eq_mul, mul_comm]
  have hcent (z : Vec N) : L (b - z) (A z - A b) = centered z := by
    change L (b - z) (B z • q - B b • q) = L (b - z) q * (B z - B b)
    rw [← sub_smul, map_smul, smul_eq_mul, mul_comm]
  have hcenter : (∫ z : Vec N, line z) = ∫ z : Vec N, centered z :=
    (integral_congr_ae (Eventually.of_forall hunc)).symm.trans
      (hcancel.trans (integral_congr_ae (Eventually.of_forall hcent)))
  have hdom (z : Vec N) : ‖centered z‖ ≤ (K : ℝ) * moment (b - z) := by
    have hh := hB_le z b
    rw [norm_sub_rev z b] at hh
    change ‖κ (b - z) * (B z - B b)‖ ≤
      (K : ℝ) * (‖κ (b - z)‖ * ‖b - z‖ ^ (α : ℝ))
    rw [norm_mul, mul_left_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have hm : Integrable moment := integrable_norm_heatKernel_third_directional_mul_rpow ht α d p q
  obtain ⟨href, href_eq⟩ := segmentMoment_reflect b hm
  have hmaj : Integrable (fun z : Vec N => (K : ℝ) * moment (b - z)) :=
    href.const_mul _
  have hcont : Continuous centered :=
    (hκ.comp (continuous_const.sub continuous_id)).mul (hB.sub continuous_const)
  have hi : Integrable centered :=
    hmaj.mono' hcont.aestronglyMeasurable (Eventually.of_forall hdom)
  rw [hcenter]
  calc
    _ ≤ ∫ z : Vec N, ‖centered z‖ := norm_integral_le_integral_norm centered
    _ ≤ ∫ z : Vec N, (K : ℝ) * moment (b - z) :=
      integral_mono_ae hi.norm hmaj (Eventually.of_forall hdom)
    _ = _ := by rw [integral_const_mul, href_eq]

private theorem segmentMoment_integrate_line
    (κ B : Vec N → ℝ) (center : ℝ → Vec N) (C : ℝ)
    (hκi : Integrable (fun z : Vec N => ‖κ z‖))
    (hB_bdd : ∃ M : ℝ, ∀ z, ‖B z‖ ≤ M) :
    let line : ℝ → Vec N → ℝ := fun s z => κ (center s - z) * B z
    Continuous (fun sz : ℝ × Vec N => line sz.1 sz.2) →
    (∀ s : ℝ, ‖∫ z : Vec N, line s z‖ ≤ C) →
    ‖∫ z : Vec N, ∫ s in (0 : ℝ)..1, line s z‖ ≤ C := by
  intro line hline hs_bound
  have hslice (s : ℝ) : Continuous (line s) :=
    hline.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := hB_bdd
  have hdom_line (s : ℝ) (z : Vec N) : ‖line s z‖ ≤ M * ‖κ (center s - z)‖ := by
    change ‖κ (center s - z) * B z‖ ≤ _
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
  have hmaj_line (s : ℝ) : Integrable (fun z : Vec N => M * ‖κ (center s - z)‖) :=
    ((segmentMoment_reflect (center s) hκi).1).const_mul M
  have hline_i (s : ℝ) : Integrable (line s) :=
    (hmaj_line s).mono' (hslice s).aestronglyMeasurable (Eventually.of_forall (hdom_line s))
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hconst_i (c : ℝ) : Integrable (fun _ : ℝ => c) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => c)).intervalIntegrable 0 1).1
  have hnorm_i : Integrable (fun s : ℝ => ∫ z : Vec N, ‖line s z‖) μ := by
    refine (hconst_i (M * (∫ z : Vec N, ‖κ z‖))).mono' ?_ ?_
    · exact hline.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg (line s z))]
      calc
        _ ≤ ∫ z : Vec N, M * ‖κ (center s - z)‖ :=
          integral_mono_ae (hline_i s).norm (hmaj_line s) (Eventually.of_forall (hdom_line s))
        _ = _ := by rw [integral_const_mul, (segmentMoment_reflect (center s) hκi).2]
  have hprod : Integrable (fun sz : ℝ × Vec N => line sz.1 sz.2)
      (μ.prod (volume : Measure (Vec N))) :=
    (integrable_prod_iff hline.aestronglyMeasurable).2
      ⟨Eventually.of_forall hline_i, hnorm_i⟩
  have hswap : (∫ z : Vec N, ∫ s in (0 : ℝ)..1, line s z) =
      ∫ s : ℝ, (∫ z : Vec N, line s z) ∂μ := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap hprod).symm
  let I : ℝ → ℝ := fun s => ∫ z : Vec N, line s z
  have hI : Integrable I μ := by
    refine hnorm_i.mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact hline.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact norm_integral_le_integral_norm (line s)
  rw [hswap]
  change ‖∫ s : ℝ, I s ∂μ‖ ≤ _
  calc
    _ ≤ ∫ s : ℝ, ‖I s‖ ∂μ := norm_integral_le_integral_norm I
    _ ≤ ∫ _ : ℝ, C ∂μ :=
      integral_mono_ae hI.norm (hconst_i C) (Eventually.of_forall hs_bound)
    _ = C := by
      change (∫ _ in Ioc (0 : ℝ) 1, C) = C
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul]
private theorem segmentMoment_scalar_bound {t : ℝ} (ht : 0 < t)
    (α : ℝ≥0) {K : ℝ≥0} (x x' p q : Vec N) (B : Vec N → ℝ)
    (hB : Continuous B) (hB_bdd : ∃ M : ℝ, ∀ z, ‖B z‖ ≤ M)
    (hB_le : ∀ u v, ‖B u - B v‖ ≤ (K : ℝ) * ‖u - v‖ ^ (α : ℝ)) :
    ‖∫ z : Vec N,
        ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x' - z) p) q -
          (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) p) q) * B z‖ ≤
      (K : ℝ) * t ^ (((α : ℝ) - 3) / 2) *
        (∫ z : Vec N,
          ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ *
            ‖z‖ ^ (α : ℝ)) := by
  let d : Vec N := x' - x
  let center : ℝ → Vec N := fun s => x + s • d
  let κ : ℝ → Vec N → ℝ := fun u z =>
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel u))) z d) p) q
  let line : ℝ → Vec N → ℝ := fun s z => κ t (center s - z) * B z
  let moment : ℝ → Vec N → ℝ := fun u z => ‖κ u z‖ * ‖z‖ ^ (α : ℝ)
  let H : Vec N → Vec N →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fderiv ℝ (heatKernel t)) z p
  let J : Vec N → ℝ := fun z => (H (x' - z) q - H (x - z) q) * B z
  change ‖∫ z : Vec N, J z‖ ≤ (K : ℝ) * t ^ (((α : ℝ) - 3) / 2) *
    (∫ z : Vec N, moment 1 z)
  have hsmooth₁ : ContDiff ℝ 2 (fderiv ℝ (heatKernel t : Vec N → ℝ)) :=
    (segmentMoment_kernel_smooth ht).fderiv_right (by norm_num)
  have hsmooth₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel t : Vec N → ℝ))) :=
    hsmooth₁.fderiv_right (by norm_num)
  have hH : ContDiff ℝ 1 H := hsmooth₂.clm_apply contDiff_const
  have hD (z : Vec N) : fderiv ℝ H z d q = κ t z :=
    congrArg (fun L : Vec N →L[ℝ] ℝ => L q)
      (segmentMoment_fderiv_eval (hsmooth₂.differentiable (by norm_num)) z d p)
  have hprofile : (fun z : Vec N => fderiv ℝ H z d q) = κ t := funext hD
  have hκc : Continuous (κ t) := by
    rw [← hprofile]
    exact ((hH.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  let P : Vec N → (Vec N →L[ℝ] ℝ) →L[ℝ] ℝ := fun z =>
    (ContinuousLinearMap.apply ℝ ℝ q).smulRight (B z)
  have hleft (z : Vec N) : P z (H (x' - z) - H (x - z)) = J z := by
    change (H (x' - z) - H (x - z)) q * B z = (H (x' - z) q - H (x - z) q) * B z
    rw [ContinuousLinearMap.sub_apply]
  have hright (z : Vec N) (s : ℝ) :
      P z (fderiv ℝ H (x + s • (x' - x) - z) (x' - x)) = line s z := by
    change fderiv ℝ H (center s - z) d q * B z = κ t (center s - z) * B z
    rw [hD]
  have hsegment : (∫ z : Vec N, J z) = ∫ z : Vec N, ∫ s in (0 : ℝ)..1, line s z := by
    simpa only [hleft, hright] using
      (integral_convolution_sub_eq_segment_integral (μ := volume) H hH P x' x)
  have hline : Continuous (fun sz : ℝ × Vec N => line sz.1 sz.2) := by
    have hc : Continuous center :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hκc.comp ((hc.comp continuous_fst).sub continuous_snd)).mul
      (hB.comp continuous_snd)
  have hκi : Integrable (fun z : Vec N => ‖κ t z‖) := by
    simpa only [NNReal.coe_zero, Real.rpow_zero, mul_one] using
      integrable_norm_heatKernel_third_directional_mul_rpow ht 0 d p q
  let C : ℝ := (K : ℝ) * (∫ z : Vec N, moment t z)
  have hs_bound (s : ℝ) : ‖∫ z : Vec N, line s z‖ ≤ C :=
    segmentMoment_centered_bound ht α (center s) d p q B hB hB_bdd hB_le hκc
  have hsegment_bound : ‖∫ z : Vec N, ∫ s in (0 : ℝ)..1, line s z‖ ≤ C :=
    segmentMoment_integrate_line (κ t) B center C hκi hB_bdd hline hs_bound
  have hscale : (∫ z : Vec N, moment t z) =
      t ^ (((α : ℝ) - 3) / 2) * (∫ z : Vec N, moment 1 z) :=
    integral_norm_heatKernel_third_directional_mul_rpow_eq_scaled_unit ht α d p q
  calc
    _ = ‖∫ z : Vec N, ∫ s in (0 : ℝ)..1, line s z‖ :=
      congrArg (fun a : ℝ => ‖a‖) hsegment
    _ ≤ C := hsegment_bound
    _ = _ := by
      change (K : ℝ) * (∫ z : Vec N, moment t z) = _
      rw [hscale, mul_assoc]

/-- The pointwise long-time bound for a directional heat Hessian increment.
The displacement is included in the first direction of the weighted moment. -/
theorem norm_heatHessian_segment_increment_le_unitThirdMoment
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {t : ℝ} (ht : 0 < t) (α : ℝ≥0) (hα : 0 < α) (_hα₁ : α < 1)
    (K : ℝ≥0) (A : Vec N → F) (hA_bdd : ∃ M : ℝ, ∀ z, ‖A z‖ ≤ M)
    (hA : HolderWith K α A) (x x' p q : Vec N) :
    ‖∫ z : Vec N,
        ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x' - z) p) q -
          (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) p) q) • A z‖ ≤
      (K : ℝ) * t ^ (((α : ℝ) - 3) / 2) *
        (∫ z : Vec N,
          ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ *
            ‖z‖ ^ (α : ℝ)) := by
  let D : Vec N → ℝ := fun z =>
    (fderiv ℝ (fderiv ℝ (heatKernel t)) (x' - z) p) q -
      (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) p) q
  let f : Vec N → F := fun z => D z • A z
  let I : F := ∫ z : Vec N, f z
  change ‖I‖ ≤ _
  have hR : 0 ≤ (K : ℝ) * t ^ (((α : ℝ) - 3) / 2) *
      (∫ z : Vec N,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ *
          ‖z‖ ^ (α : ℝ)) :=
    mul_nonneg (mul_nonneg K.coe_nonneg (Real.rpow_nonneg ht.le _))
      (integral_nonneg fun z =>
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
  by_cases hf : Integrable f
  · by_cases hI : I = 0
    · rwa [hI, norm_zero]
    have hn : ‖I‖ ≠ 0 := fun h => hI (norm_eq_zero.mp h)
    obtain ⟨L, hL, hLI⟩ := exists_dual_vector ℝ I hn
    let B : Vec N → ℝ := fun z => L (A z)
    have hnorm (v : F) : ‖L v‖ ≤ ‖v‖ := by
      simpa only [hL, one_mul] using L.le_opNorm v
    have hB : Continuous B := L.continuous.comp (hA.continuous hα)
    obtain ⟨M, hM⟩ := hA_bdd
    have hB_bdd : ∃ M : ℝ, ∀ z, ‖B z‖ ≤ M :=
      ⟨M, fun z => (hnorm (A z)).trans (hM z)⟩
    have hB_le (u v : Vec N) : ‖B u - B v‖ ≤ (K : ℝ) * ‖u - v‖ ^ (α : ℝ) := by
      change ‖L (A u) - L (A v)‖ ≤ _
      rw [← map_sub]
      exact (hnorm _).trans (by simpa only [dist_eq_norm] using hA.dist_le u v)
    have heq : (∫ z : Vec N, D z * B z) = L I := by
      change (∫ z : Vec N, D z • L (A z)) = L (∫ z : Vec N, f z)
      simp only [← map_smul]
      first
      | exact L.integral_comp_comm hf
      | exact (L.integral_comp_comm hf).symm
    have hb := segmentMoment_scalar_bound ht α x x' p q B hB hB_bdd hB_le
    change ‖∫ z : Vec N, D z * B z‖ ≤ _ at hb
    have hLI' : L I = ‖I‖ := by simpa using hLI
    rwa [heq, hLI', Real.norm_of_nonneg (norm_nonneg I)] at hb
  · have hzero : I = 0 := integral_undef hf
    rwa [hzero, norm_zero]

end Schauder
