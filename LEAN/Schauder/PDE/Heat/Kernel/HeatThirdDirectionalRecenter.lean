import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalDilation
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Schauder.PDE.Heat.Kernel.GaussianCancellation

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped NNReal RealInnerProductSpace

variable {N : ℕ}

private noncomputable def thirdDirectionalKernel (t : ℝ) (z a b : Vec N) :
    Vec N →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) z a) b

private theorem recenter_heatKernel_one_eq_gaussian :
    (heatKernel 1 : Vec N → ℝ) =
      fun z => (∫ y : Vec N, heatGaussian y)⁻¹ • heatGaussian z := by
  funext z
  simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, smul_eq_mul]

private theorem recenter_heatGaussian_contDiff :
    ContDiff ℝ 3 (heatGaussian : Vec N → ℝ) := by
  have hid : ContDiff ℝ 3 (fun z : Vec N => z) := contDiff_id
  have hinner : ContDiff ℝ 3 (fun z : Vec N => ⟪z, z⟫) :=
    ContDiff.inner ℝ hid hid
  have harg : ContDiff ℝ 3 (fun z : Vec N => -⟪z, z⟫ / 4) := by
    simp only [div_eq_mul_inv]
    exact hinner.neg.mul contDiff_const
  have hprofile : (heatGaussian : Vec N → ℝ) =
      Real.exp ∘ (fun z : Vec N => -⟪z, z⟫ / 4) := by
    funext z
    simp only [Function.comp_apply, heatGaussian, real_inner_self_eq_norm_sq]
  rw [hprofile]
  exact Real.contDiff_exp.comp harg

private theorem recenter_heatKernel_contDiff {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 3 (heatKernel t : Vec N → ℝ) := by
  have hunit : ContDiff ℝ 3 (heatKernel 1 : Vec N → ℝ) := by
    rw [recenter_heatKernel_one_eq_gaussian]
    simp only [smul_eq_mul]
    exact contDiff_const.mul recenter_heatGaussian_contDiff
  have hkernel : (heatKernel t : Vec N → ℝ) =
      fun z => ((Real.sqrt t) ^ Module.finrank ℝ (Vec N))⁻¹ *
        heatKernel 1 ((Real.sqrt t)⁻¹ • z) := by
    funext z
    exact heatKernel_eq_inv_sqrt_pow_mul_unit ht z
  let L : Vec N →L[ℝ] Vec N := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec N)
  rw [hkernel]
  exact contDiff_const.mul (hunit.comp L.contDiff)

private theorem recenter_fderiv_const_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ℝ) {f : Vec N → F} (hf : Differentiable ℝ f) :
    fderiv ℝ (fun z => c • f z) = fun z => c • fderiv ℝ f z := by
  funext z
  exact ((hf z).hasFDerivAt.const_smul c).fderiv

private theorem recenter_fderiv_eval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec N → Vec N →L[ℝ] F} (hf : Differentiable ℝ f)
    (z u v : Vec N) :
    fderiv ℝ (fun y => f y v) z u = fderiv ℝ f z u v := by
  have hv : HasFDerivAt (fun _ : Vec N => v) (0 : Vec N →L[ℝ] Vec N) z := by
    apply hasFDerivAt_const
  have h := ((hf z).hasFDerivAt.clm_apply hv).fderiv
  simpa using congrArg (fun D : Vec N →L[ℝ] F => D u) h

private theorem continuous_thirdDirectionalKernel {t : ℝ} (ht : 0 < t) (a b : Vec N) :
    Continuous (fun z => thirdDirectionalKernel t z a b) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (heatKernel t : Vec N → ℝ)) :=
    (recenter_heatKernel_contDiff ht).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel t : Vec N → ℝ))) :=
    h₁.fderiv_right (by norm_num)
  let H : Vec N → Vec N →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fderiv ℝ (heatKernel t : Vec N → ℝ)) z b
  have hH : ContDiff ℝ 1 H := h₂.clm_apply contDiff_const
  have hD : ContDiff ℝ 0 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hprofile : (fun z => thirdDirectionalKernel t z a b) =
      fun z => fderiv ℝ H z a := by
    funext z
    exact (recenter_fderiv_eval (h₂.differentiable (by norm_num)) z a b).symm
  rw [hprofile]
  exact hD.continuous.clm_apply continuous_const

private noncomputable def recenter_gaussian_third (z a b w : Vec N) : ℝ :=
  fderiv ℝ (fun y : Vec N =>
    fderiv ℝ (fun x : Vec N => fderiv ℝ heatGaussian x w) y b) z a

private theorem recenter_unit_third_apply (z a b w : Vec N) :
    thirdDirectionalKernel 1 z a b w =
      (∫ y : Vec N, heatGaussian y)⁻¹ * recenter_gaussian_third z a b w := by
  let c : ℝ := (∫ y : Vec N, heatGaussian y)⁻¹
  have hG : ContDiff ℝ 3 (heatGaussian : Vec N → ℝ) := recenter_heatGaussian_contDiff
  have hG₁ : ContDiff ℝ 2 (fderiv ℝ (heatGaussian : Vec N → ℝ)) :=
    hG.fderiv_right (by norm_num)
  have hG₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ))) :=
    hG₁.fderiv_right (by norm_num)
  have hd₁ := hG₁.differentiable (by norm_num)
  have hd₂ := hG₂.differentiable (by norm_num)
  have hprofile :
      (fun y : Vec N => fderiv ℝ (fun x : Vec N => fderiv ℝ heatGaussian x w) y b) =
        fun y => fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ)) y b w := by
    funext y
    exact recenter_fderiv_eval hd₁ y b w
  have hb : Differentiable ℝ
      (fun y : Vec N => fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ)) y b) :=
    hd₂.clm_apply (differentiable_const b)
  have hgaussian :
      recenter_gaussian_third z a b w =
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ))) z a) b) w := by
    unfold recenter_gaussian_third
    rw [hprofile, recenter_fderiv_eval hb z a w, recenter_fderiv_eval hd₂ z a b]
  have hscale₁ := recenter_fderiv_const_smul c (hG.differentiable (by norm_num))
  have hscale₂ := recenter_fderiv_const_smul c hd₁
  have hscale₃ := recenter_fderiv_const_smul c hd₂
  unfold thirdDirectionalKernel
  rw [recenter_heatKernel_one_eq_gaussian]
  change ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y : Vec N => c • heatGaussian y)))
    z a) b) w = c * recenter_gaussian_third z a b w
  rw [hscale₁, hscale₂, hscale₃, hgaussian]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem recenter_integrable_unit_third (a b w : Vec N) :
    Integrable (fun z => thirdDirectionalKernel 1 z a b w) := by
  rcases subsingleton_or_nontrivial (Vec N) with h | h
  · letI := h
    rw [Subsingleton.elim w (0 : Vec N)]
    simp only [map_zero]
    apply integrable_zero
  · letI := h
    have hmoment : Integrable (fun z => recenter_gaussian_third z a b w) := by
      simpa only [recenter_gaussian_third, Real.rpow_zero, mul_one] using
        integrable_heatGaussian_third_moment (s := 0) le_rfl w b a
    simp_rw [recenter_unit_third_apply]
    exact hmoment.const_mul (∫ y : Vec N, heatGaussian y)⁻¹

private theorem recenter_integrable_third_slice {t : ℝ} (ht : 0 < t)
    (a b w : Vec N) :
    Integrable (fun z => thirdDirectionalKernel t z a b w) := by
  let r : ℝ := (Real.sqrt t)⁻¹
  let f : Vec N → ℝ := fun z => thirdDirectionalKernel 1 z a b w
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 ht).ne'
  have hunit : Integrable f := recenter_integrable_unit_third a b w
  have hscaled : Integrable (fun z : Vec N => f (r • z)) := by
    first
    | exact (integrable_comp_smul (μ := (volume : Measure (Vec N))) f hr).2 hunit
    | exact (integrable_comp_smul_iff (μ := (volume : Measure (Vec N))) f hr).2 hunit
    | exact hunit.comp_smul hr
    | have hf : Continuous f :=
        (continuous_thirdDirectionalKernel (by norm_num : (0 : ℝ) < 1) a b).clm_apply
          continuous_const
      let S : Vec N → Vec N := fun z => r • z
      have hS : Measurable S := (continuous_const.smul continuous_id).measurable
      have hmap : Integrable f (Measure.map S volume) := by
        dsimp only [S]
        first
        | rw [map_addHaar_smul (volume : Measure (Vec N)) hr]
        | rw [map_addHaar_smul (volume : Measure (Vec N)) r hr]
        | rw [map_addHaar_smul (μ := (volume : Measure (Vec N))) hr]
        exact hunit.smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).1 hmap
  have hdilation (z : Vec N) :
      thirdDirectionalKernel t z a b w = (r ^ N * r ^ 3) * f (r • z) :=
    heatKernel_third_fderiv_apply_eq_dilation ht z a b w
  simp_rw [hdilation]
  exact hscaled.const_mul (r ^ N * r ^ 3)

private theorem integrable_thirdDirectionalKernel {t : ℝ} (ht : 0 < t) (a b : Vec N) :
    Integrable (fun z => thirdDirectionalKernel t z a b) := by
  classical
  -- Reconstruct the kernel from fixed scalar evaluations, without expanding the flux.
  let e := Module.finBasis ℝ (Vec N)
  let d (i : Fin (Module.finrank ℝ (Vec N))) : Vec N →L[ℝ] ℝ :=
    (e.coord i).toContinuousLinearMap
  have hd (i : Fin (Module.finrank ℝ (Vec N))) (w : Vec N) :
      d i w = e.repr w i := rfl
  have hterm (i : Fin (Module.finrank ℝ (Vec N))) :
      Integrable (fun z => thirdDirectionalKernel t z a b (e i) • d i) :=
    (recenter_integrable_third_slice ht a b (e i)).smul_const (d i)
  have hsum (s : Finset (Fin (Module.finrank ℝ (Vec N)))) :
      Integrable (fun z => ∑ i ∈ s, thirdDirectionalKernel t z a b (e i) • d i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change Integrable (0 : Vec N → (Vec N →L[ℝ] ℝ))
      exact integrable_zero (Vec N) (Vec N →L[ℝ] ℝ) (volume : Measure (Vec N))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change Integrable
        ((fun z => thirdDirectionalKernel t z a b (e i) • d i) +
          (fun z => ∑ j ∈ s, thirdDirectionalKernel t z a b (e j) • d j))
      exact (hterm i).add ih
  have hkernel :
      (fun z => thirdDirectionalKernel t z a b) =
        fun z => ∑ i, thirdDirectionalKernel t z a b (e i) • d i := by
    funext z
    apply ContinuousLinearMap.ext
    intro w
    calc
      thirdDirectionalKernel t z a b w =
          thirdDirectionalKernel t z a b (∑ i, e.repr w i • e i) :=
        congrArg (fun y => thirdDirectionalKernel t z a b y) (e.sum_repr w).symm
      _ = (∑ i, thirdDirectionalKernel t z a b (e i) • d i) w := by
        rw [_root_.map_sum, ContinuousLinearMap.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, hd, smul_eq_mul]
        exact mul_comm _ _
  rw [hkernel]
  exact hsum Finset.univ

private theorem integral_thirdDirectionalKernel_apply_eq_zero {t : ℝ} (ht : 0 < t)
    (a b w : Vec N) :
    (∫ z : Vec N, thirdDirectionalKernel t z a b w) = 0 := by
  have hunit : (∫ z : Vec N, thirdDirectionalKernel 1 z a b w) = 0 := by
    rcases subsingleton_or_nontrivial (Vec N) with h | h
    · letI := h
      rw [Subsingleton.elim w (0 : Vec N)]
      simp only [map_zero]
      apply integral_zero
    · letI := h
      have hcancel : (∫ z : Vec N, recenter_gaussian_third z a b w) = 0 :=
        integral_heatGaussian_third_eq_zero w b a
      simp_rw [recenter_unit_third_apply]
      rw [integral_const_mul, hcancel, mul_zero]
  let r : ℝ := (Real.sqrt t)⁻¹
  have hdilation (z : Vec N) :
      thirdDirectionalKernel t z a b w =
        (r ^ N * r ^ 3) * thirdDirectionalKernel 1 (r • z) a b w :=
    heatKernel_third_fderiv_apply_eq_dilation ht z a b w
  simp_rw [hdilation]
  simp only [integral_const_mul,
    integral_comp_smul (μ := (volume : Measure (Vec N)))
      (fun z => thirdDirectionalKernel 1 z a b w) r,
    hunit, smul_zero, mul_zero]

private def recenter_reflection (q : Vec N) : Vec N ≃ᵐ Vec N where
  toFun x := q - x
  invFun x := q - x
  left_inv x := sub_sub_cancel q x
  right_inv x := sub_sub_cancel q x
  measurable_toFun := (continuous_const.sub continuous_id).measurable
  measurable_invFun := (continuous_const.sub continuous_id).measurable

private theorem recenter_measurePreserving_reflection (q : Vec N) :
    MeasurePreserving (recenter_reflection q)
      (volume : Measure (Vec N)) volume := by
  change MeasurePreserving (fun x : Vec N => q - x) volume volume
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure (Vec N)) q).comp
      (measurePreserving_neg (volume : Measure (Vec N)))

/-- Centering a bounded continuous flux at the evaluation point leaves its
convolution with the third directional heat-kernel derivative unchanged. -/
theorem integral_heatKernel_third_directional_convolution_eq_centered
    {t : ℝ} (ht : 0 < t) (q a b : Vec N) (A : Vec N → Vec N)
    (hA : Continuous A) (hA_bdd : ∃ M : ℝ, ∀ x, ‖A x‖ ≤ M) :
    let K : Vec N → Vec N →L[ℝ] ℝ :=
      fun z => (fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) z a) b
    (∫ x : Vec N, K (q - x) (A x)) =
      ∫ x : Vec N, K (q - x) (A x - A q) := by
  change (∫ x : Vec N, thirdDirectionalKernel t (q - x) a b (A x)) =
    ∫ x : Vec N, thirdDirectionalKernel t (q - x) a b (A x - A q)
  let J : Vec N → Vec N →L[ℝ] ℝ := fun x => thirdDirectionalKernel t (q - x) a b
  change (∫ x : Vec N, J x (A x)) = ∫ x : Vec N, J x (A x - A q)
  have hpres := recenter_measurePreserving_reflection q
  have hK_cont : Continuous (fun z => thirdDirectionalKernel t z a b) :=
    continuous_thirdDirectionalKernel ht a b
  have hK_map : Integrable (fun z => thirdDirectionalKernel t z a b)
      (Measure.map (recenter_reflection q) volume) := by
    rw [hpres.map_eq]
    exact integrable_thirdDirectionalKernel ht a b
  have hJ : Integrable J :=
    (integrable_map_measure hK_cont.aestronglyMeasurable hpres.measurable.aemeasurable).1
      hK_map
  have hJ_cont : Continuous J :=
    hK_cont.comp (continuous_const.sub continuous_id)
  have hpair (B : Vec N → Vec N) (hB : Continuous B) (C : ℝ)
      (hC : ∀ x, ‖B x‖ ≤ C) : Integrable (fun x => J x (B x)) := by
    have hmajorant : Integrable (fun x => ‖J x‖ * C) := by
      simpa only [mul_comm] using hJ.norm.const_mul C
    refine hmajorant.mono' (hJ_cont.clm_apply hB).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x =>
      ((J x).le_opNorm (B x)).trans
        (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg (J x)))
  obtain ⟨M, hM⟩ := hA_bdd
  have hflux := hpair A hA M hM
  have hconst := hpair (fun _ => A q) continuous_const ‖A q‖ (fun _ => le_rfl)
  have hcancel : (∫ x : Vec N, J x (A q)) = 0 := by
    have hslice : Continuous (fun z => thirdDirectionalKernel t z a b (A q)) :=
      hK_cont.clm_apply continuous_const
    have hchange :
        (∫ z : Vec N, thirdDirectionalKernel t z a b (A q)
          ∂Measure.map (recenter_reflection q) volume) =
          ∫ x : Vec N, J x (A q) :=
      integral_map hpres.measurable.aemeasurable hslice.aestronglyMeasurable
    rw [hpres.map_eq] at hchange
    exact hchange.symm.trans (integral_thirdDirectionalKernel_apply_eq_zero ht a b (A q))
  calc
    (∫ x : Vec N, J x (A x)) =
        (∫ x : Vec N, J x (A x)) - (∫ x : Vec N, J x (A q)) := by
      rw [hcancel, sub_zero]
    _ = (∫ x : Vec N, J x (A x) - J x (A q)) := (integral_sub hflux hconst).symm
    _ = ∫ x : Vec N, J x (A x - A q) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x =>
        (map_sub (J x) (A x) (A q)).symm)

end Schauder
