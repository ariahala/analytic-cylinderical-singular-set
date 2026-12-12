import Schauder.Basic

/-!
# Moving tangential differences onto the mollifier
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Move the difference quotient of a section onto the scalar convolution kernel. -/
theorem integral_smul_tangentialDifference_eq (K : Vec n → ℝ) (u : Vec n → E)
    (y v : Vec n) (t : ℝ)
    (hbase : Integrable (fun x => K x • u (y + x)))
    (hshift : Integrable (fun x => K (x - t • v) • u (y + x))) :
    (∫ x, K x • (t⁻¹ • (u (y + x + t • v) - u (y + x)))) =
      ∫ x, (t⁻¹ * (K (x - t • v) - K x)) • u (y + x) := by
  let a := t • v
  let F₁ (x : Vec n) := K (x - a) • u (y + x)
  have hpoint (x : Vec n) : F₁ (x + a) = K x • u (y + x + a) := by
    simp only [F₁, add_sub_cancel_right, add_assoc]
  have htranslate := measurePreserving_add_right (volume : Measure (Vec n)) a
  have hcomp : Integrable (F₁ ∘ fun x => x + a) volume :=
    htranslate.integrable_comp_of_integrable (show Integrable F₁ volume from hshift)
  have htranslated : Integrable (fun x => K x • u (y + x + t • v)) :=
    hcomp.congr (Eventually.of_forall hpoint)
  have hchange : (∫ x : Vec n, K x • u (y + x + t • v)) =
      ∫ x, K (x - t • v) • u (y + x) := by
    calc
      _ = ∫ x, F₁ (x + a) := integral_congr_ae (Eventually.of_forall fun x => (hpoint x).symm)
      _ = ∫ x, F₁ x := integral_add_right_eq_self F₁ a
  have hleft (x : Vec n) : K x • (t⁻¹ • (u (y + x + t • v) - u (y + x))) =
      t⁻¹ • (K x • u (y + x + t • v) - K x • u (y + x)) := by
    rw [smul_comm (K x) t⁻¹, smul_sub (K x)]
  have hright (x : Vec n) : (t⁻¹ * (K (x - t • v) - K x)) • u (y + x) =
      t⁻¹ • (K (x - t • v) • u (y + x) - K x • u (y + x)) := by
    rw [mul_smul, sub_smul]
  simp only [hleft, hright, integral_smul, integral_sub htranslated hbase,
    integral_sub hshift hbase, hchange]

/-- Bound the integral against the moved difference kernel by its L¹ norm. -/
theorem norm_integral_kernelDifference_smul_le (K : Vec n → ℝ) (u : Vec n → E)
    (v : Vec n) (t M : ℝ) (hK : Integrable K)
    (hM : ∀ x, K (x - t • v) ≠ K x → ‖u x‖ ≤ M) :
    ‖∫ x, (t⁻¹ * (K (x - t • v) - K x)) • u x‖ ≤
      (∫ x, ‖t⁻¹ * (K (x - t • v) - K x)‖) * M := by
  let D (x : Vec n) := t⁻¹ * (K (x - t • v) - K x)
  have hKshift : Integrable (fun x => K (x - t • v)) := by
    have hcomp := (measurePreserving_add_right (volume : Measure (Vec n))
      (-(t • v))).integrable_comp_of_integrable hK
    change Integrable (fun x => K (x + -(t • v))) at hcomp
    simpa only [sub_eq_add_neg] using hcomp
  have hD : Integrable D := (hKshift.sub hK).const_mul _
  calc
    ‖∫ x, D x • u x‖ ≤ ∫ x, ‖D x • u x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖D x‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hD.norm.const_mul M)
      refine Eventually.of_forall fun x => ?_
      change ‖D x • u x‖ ≤ M * ‖D x‖
      by_cases hx : K (x - t • v) = K x
      · simp only [D, hx, sub_self, mul_zero, zero_smul, norm_zero, le_refl]
      · rw [norm_smul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- The moved difference quotient is bounded by the kernel's L¹ difference times
the section bound on the region where the kernel difference is nonzero. -/
theorem norm_integral_smul_tangentialDifference_le (K : Vec n → ℝ) (u : Vec n → E)
    (y v : Vec n) (t M : ℝ) (hK : Integrable K)
    (hbase : Integrable (fun x => K x • u (y + x)))
    (hshift : Integrable (fun x => K (x - t • v) • u (y + x)))
    (hM : ∀ x, K (x - t • v) ≠ K x → ‖u (y + x)‖ ≤ M) :
    ‖∫ x, K x • (t⁻¹ • (u (y + x + t • v) - u (y + x)))‖ ≤
      (∫ x, ‖t⁻¹ * (K (x - t • v) - K x)‖) * M := by
  rw [integral_smul_tangentialDifference_eq K u y v t hbase hshift]
  exact norm_integral_kernelDifference_smul_le K (fun x => u (y + x)) v t M hK hM

private theorem integral_fderiv_unitSegment_eq (K : Vec n → ℝ) (hK : ContDiff ℝ 1 K)
    (x v : Vec n) {t : ℝ} (ht : t ≠ 0) :
    (∫ s in Ioc (0 : ℝ) 1, fderiv ℝ K (x + (t * s) • v) v) =
      t⁻¹ * (K (x + t • v) - K x) := by
  let path (s : ℝ) := x + (t * s) • v
  let L (s : ℝ) := fderiv ℝ K (path s) v
  have hpath : Continuous path :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hL : Continuous L :=
    ((hK.continuous_fderiv (by simp)).comp hpath).clm_apply continuous_const
  have hderiv (s : ℝ) : HasDerivAt (K ∘ path) (t * L s) s := by
    have hmul : HasDerivAt (fun z : ℝ => t * z) t s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
    have hp : HasDerivAt path (t • v) s := (hmul.smul_const v).const_add x
    have h := (hK.differentiable (by norm_num) (path s)).hasFDerivAt.comp_hasDerivAt s hp
    simpa only [L, map_smul, smul_eq_mul] using h
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hscaled : (∫ s in Ioc (0 : ℝ) 1, t * L s) = K (x + t • v) - K x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01
      (hK.continuous.comp hpath).continuousOn (fun s _ => hderiv s)
      ((continuous_const.mul hL).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le h01] at h
    simpa only [Function.comp_def, path, mul_one, mul_zero, zero_smul, add_zero] using h
  rw [integral_const_mul] at hscaled
  change (∫ s in Ioc (0 : ℝ) 1, L s) = _
  rw [← hscaled, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

set_option maxHeartbeats 800000 in
/-- The L¹ norm of a translated kernel difference quotient is controlled by the
L¹ norm of the first derivative, uniformly in the signed step. -/
theorem integral_norm_kernelDifference_le (K : Vec n → ℝ) (hK : ContDiff ℝ 1 K)
    (hcompact : HasCompactSupport K) (v : Vec n) (t : ℝ) :
    (∫ x, ‖t⁻¹ * (K (x - t • v) - K x)‖) ≤
      ‖v‖ * ∫ x, ‖fderiv ℝ K x‖ := by
  by_cases ht : t = 0
  · simp only [ht, inv_zero, zero_mul, norm_zero, integral_zero]
    exact mul_nonneg (norm_nonneg _) (integral_nonneg fun x => norm_nonneg _)
  let w := -v
  let D (x : Vec n) := ‖fderiv ℝ K x‖
  let G (p : ℝ × Vec n) := D (p.2 + (t * p.1) • w)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hDcont : Continuous D := (hK.continuous_fderiv (by simp)).norm
  have hD : Integrable D := hDcont.integrable_of_hasCompactSupport (hcompact.fderiv ℝ).norm
  have hGcont : Continuous G := hDcont.comp
    (continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const))
  have htranslate (s : ℝ) : (∫ x : Vec n, G (s, x)) = ∫ x, D x :=
    integral_add_right_eq_self D ((t * s) • w)
  have hGnorm (p : ℝ × Vec n) : ‖G p‖ = G p := Real.norm_of_nonneg (norm_nonneg _)
  have hGmeas : AEStronglyMeasurable G (μ.prod (volume : Measure (Vec n))) :=
    hGcont.aestronglyMeasurable
  have hG : Integrable G (μ.prod (volume : Measure (Vec n))) := by
    refine (integrable_prod_iff hGmeas).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun s => ?_
      let a : Vec n := (t * s) • w
      change Integrable (D ∘ fun x => x + a) (volume : Measure (Vec n))
      exact (measurePreserving_add_right (volume : Measure (Vec n)) a)
        |>.integrable_comp_of_integrable hD
    · have hconst : Integrable (fun _ : ℝ => ∫ x, D x) μ :=
        continuous_const.integrableOn_Ioc
      simpa only [hGnorm, htranslate] using hconst
  have hpoint (x : Vec n) : ‖t⁻¹ * (K (x - t • v) - K x)‖ ≤
      ‖v‖ * ∫ s, G (s, x) ∂μ := by
    let L (s : ℝ) := fderiv ℝ K (x + (t * s) • w) w
    have hFTC : (∫ s, L s ∂μ) = t⁻¹ * (K (x - t • v) - K x) := by
      simpa only [sub_eq_add_neg, smul_neg, w, L, μ] using
        integral_fderiv_unitSegment_eq K hK x w ht
    rw [← hFTC]
    have hsec : Integrable (fun s => G (s, x)) μ :=
      (hGcont.comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc
    calc
      ‖∫ s, L s ∂μ‖ ≤ ∫ s, ‖L s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, ‖v‖ * G (s, x) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hsec.const_mul _)
        refine Eventually.of_forall fun s => ?_
        simpa only [L, G, D, w, norm_neg, mul_comm] using
          (fderiv ℝ K (x + (t * s) • w)).le_opNorm w
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ ∫ x, ‖v‖ * (∫ s, G (s, x) ∂μ) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hG.integral_prod_right.const_mul _) (Eventually.of_forall hpoint)
    _ = ‖v‖ * (∫ x : Vec n, (∫ s : ℝ, G (s, x) ∂μ)) := integral_const_mul _ _
    _ = ‖v‖ * (∫ s : ℝ, (∫ x : Vec n, G (s, x)) ∂μ) :=
      congrArg (‖v‖ * ·) (integral_integral_swap (f := fun s x => G (s, x)) hG).symm
    _ = _ := by
      simp_rw [htranslate]
      simp [μ, D, Measure.real_def, Real.volume_Ioc]

/-- Bound the smoothed difference quotient by the first derivative of the kernel
and the section bound, uniformly in the signed step. -/
theorem norm_integral_smul_tangentialDifference_le_derivative (K : Vec n → ℝ)
    (hK : ContDiff ℝ 1 K) (hcompact : HasCompactSupport K) (u : Vec n → E)
    (y v : Vec n) (t M : ℝ) (hM₀ : 0 ≤ M)
    (hbase : Integrable (fun x => K x • u (y + x)))
    (hshift : Integrable (fun x => K (x - t • v) • u (y + x)))
    (hM : ∀ x, K (x - t • v) ≠ K x → ‖u (y + x)‖ ≤ M) :
    ‖∫ x, K x • (t⁻¹ • (u (y + x + t • v) - u (y + x)))‖ ≤
      (‖v‖ * ∫ x, ‖fderiv ℝ K x‖) * M :=
  (norm_integral_smul_tangentialDifference_le K u y v t M
    (hK.continuous.integrable_of_hasCompactSupport hcompact) hbase hshift hM).trans
    (mul_le_mul_of_nonneg_right (integral_norm_kernelDifference_le K hK hcompact v t) hM₀)

/-- Mass-preserving dilation by `r` scales the derivative's L¹ norm by `r⁻¹`. -/
theorem integral_norm_fderiv_dilatedKernel (K : Vec n → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, ‖fderiv ℝ (fun z => (r ^ n)⁻¹ * K (r⁻¹ • z)) x‖) =
      r⁻¹ * ∫ x, ‖fderiv ℝ K x‖ := by
  let c : ℝ := (r ^ n)⁻¹
  let a : ℝ := r⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hr.le
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hr.le n)
  have hshape (x : Vec n) : fderiv ℝ (fun z => (r ^ n)⁻¹ * K (r⁻¹ • z)) x =
      (c * a) • fderiv ℝ K (a • x) := by
    change fderiv ℝ (c • (fun z : Vec n => K (a • z))) x = _
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
  have hJacobian : (∫ x, ‖fderiv ℝ K (a • x)‖) = r ^ n * ∫ x, ‖fderiv ℝ K x‖ := by
    simpa only [a, finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec n))
        (fun x => ‖fderiv ℝ K x‖) a (hR := ha)
  have hcancel : (c * a) * r ^ n = r⁻¹ := by
    change ((r ^ n)⁻¹ * r⁻¹) * r ^ n = r⁻¹
    rw [mul_right_comm _ r⁻¹, inv_mul_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
  simp_rw [hshape, norm_smul, Real.norm_of_nonneg (mul_nonneg hc ha)]
  rw [integral_const_mul, hJacobian, ← mul_assoc, hcancel]

end

end Schauder.Analyticity
