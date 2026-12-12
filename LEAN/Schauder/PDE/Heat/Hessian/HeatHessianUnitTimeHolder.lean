import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeBochner
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeNormIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianFiniteTimeIncrement

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ENNReal

private theorem unitTime_integrable_heatHessian_apply
    {N : ℕ} [Nontrivial (Vec N)] {t : ℝ} (ht : 0 < t) (p q : Vec N) :
    Integrable (fun z : Vec N => (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q) := by
  let c : ℝ := (∫ z : Vec N, heatGaussian z)⁻¹
  let κ (z : Vec N) : ℝ := (fderiv ℝ (fderiv ℝ heatGaussian) z p) q
  have hsq : ContDiff ℝ 2 (fun z : Vec N => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun z : Vec N => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hG : ContDiff ℝ 2 (heatGaussian : Vec N → ℝ) := Real.contDiff_exp.comp harg
  have hD : Differentiable ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ)) :=
    (hG.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
      (by norm_num)
  have heval (z : Vec N) :
      κ z = fderiv ℝ (fun w : Vec N => fderiv ℝ heatGaussian w q) z p := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp z
      (hD z).hasFDerivAt).fderiv
    exact (congrArg (fun L : Vec N →L[ℝ] ℝ => L p) h).symm
  have hκ : Integrable κ := by
    have hκeq : κ = fun z : Vec N =>
        fderiv ℝ (fun w : Vec N => fderiv ℝ heatGaussian w q) z p :=
      funext heval
    rw [hκeq]
    simpa only [Real.rpow_zero, mul_one] using
      integrable_heatGaussian_hessian_moment (s := 0) le_rfl q p
  have hunit : (heatKernel 1 : Vec N → ℝ) = fun z => c * heatGaussian z := by
    funext z
    simp only [heatKernel, c, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hfirst : fderiv ℝ (heatKernel 1 : Vec N → ℝ) =
      fun z => c • fderiv ℝ heatGaussian z := by
    rw [hunit]
    funext z
    exact ((hG.differentiable (by norm_num) z).hasFDerivAt.const_mul c).fderiv
  have hsecond (z : Vec N) :
      (fderiv ℝ (fderiv ℝ (heatKernel 1)) z p) q = c * κ z := by
    have hz : HasFDerivAt (fun w : Vec N => c • fderiv ℝ heatGaussian w)
        (c • fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ)) z) z :=
      (hD z).hasFDerivAt.const_smul c
    rw [hfirst, hz.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, κ]
  let b : ℝ := (Real.sqrt t)⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.2 ht)
  have hscaled : Integrable (fun z : Vec N => κ (b • z)) := by
    first
    | rw [integrable_comp_smul_iff] <;> assumption
    | exact (integrable_comp_smul_iff (μ := volume) hb.ne').2 hκ
    | exact (integrable_comp_smul_iff (μ := volume) κ hb.ne').2 hκ
    | exact (integrable_comp_smul_iff (μ := volume) (f := κ) hb.ne').2 hκ
    | exact (integrable_comp_smul_iff (μ := volume) κ b hb.ne').2 hκ
    | exact (Measure.integrable_comp_smul_iff (μ := volume) κ hb.ne').2 hκ
  have hscale (z : Vec N) :
      (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q =
        (b ^ N * t⁻¹ * c) * κ (b • z) := by
    rw [fderiv_fderiv_heatKernel_eq_scaled_unit ht, hsecond]
    change (b ^ N * t⁻¹) * (c * κ (b • z)) = _
    simp only [mul_assoc]
  simp_rw [hscale]
  exact hscaled.const_mul _

-- Reflect and translate each endpoint separately. Spatial integrability
-- justifies subtracting the two Bochner integrals in either representation.
private theorem unitTime_endpoint_eq_translated
    {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {κ : Vec N → ℝ} (hκ : Integrable κ) {A : Vec N → F} (hA : Continuous A)
    {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B) (x x' : Vec N) :
    (∫ z : Vec N, (κ (x' - z) - κ (x - z)) • A z) =
      ∫ z : Vec N, κ z • (A (x' - z) - A (x - z)) := by
  let f (b z : Vec N) : F := κ z • A (b - z)
  let g (b z : Vec N) : F := κ (b - z) • A z
  have hf (b : Vec N) : Integrable (f b) := by
    refine (hκ.norm.const_mul B).mono'
      (hκ.aestronglyMeasurable.smul
        (hA.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z => ?_
    change ‖κ z • A (b - z)‖ ≤ B * ‖κ z‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (b - z)) (norm_nonneg _)
  have hreflect (b : Vec N) :
      Integrable (g b) ∧ (∫ z : Vec N, g b z) = ∫ z : Vec N, f b z := by
    let R : Vec N ≃ₜ Vec N :=
      { toEquiv :=
          { toFun := fun z => b - z
            invFun := fun z => b - z
            left_inv := fun z => sub_sub_cancel b z
            right_inv := fun z => sub_sub_cancel b z }
        continuous_toFun := continuous_const.sub continuous_id
        continuous_invFun := continuous_const.sub continuous_id }
    have hR : MeasurePreserving R (volume : Measure (Vec N)) volume := by
      change MeasurePreserving (fun z : Vec N => b - z) volume volume
      first
      | exact measurePreserving_sub_left volume b
      | exact measurePreserving_sub_left (μ := volume) b
      | exact Measure.measurePreserving_sub_left volume b
      | simpa only [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left volume b).comp
            (measurePreserving_neg (volume : Measure (Vec N)))
    have hEmb : MeasurableEmbedding R := R.toMeasurableEquiv.measurableEmbedding
    have heq : f b ∘ R = g b := by
      funext z
      change κ (b - z) • A (b - (b - z)) = κ (b - z) • A z
      rw [sub_sub_cancel b z]
    rw [← heq]
    exact ⟨(hR.integrable_comp_emb hEmb).2 (hf b), hR.integral_comp hEmb (f b)⟩
  simp_rw [sub_smul, smul_sub]
  change (∫ z : Vec N, g x' z - g x z) = ∫ z : Vec N, f x' z - f x z
  rw [integral_sub (hreflect x').1 (hreflect x).1, integral_sub (hf x') (hf x),
    (hreflect x').2, (hreflect x).2]

/-- The unit-time integral of the endpoint heat Hessian increment is absolutely
integrable and obeys the Hölder estimate obtained by splitting at the squared
endpoint distance. The short-time constant is uniform in the Banach target. -/
theorem integrableOn_and_norm_setIntegral_heatHessian_increment_unitTime
    (N : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ D : ℝ≥0, ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K : ℝ≥0) (A : Vec N → F) (hA_bdd : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B)
      (hA : HolderWith K α A) (x x' p q : Vec N),
      0 < ‖x - x'‖ → ‖x - x'‖ < 1 →
      let d := ‖x - x'‖
      let a : ℝ := α
      let H (t : ℝ) (y : Vec N) : ℝ :=
        (fderiv ℝ (fderiv ℝ (heatKernel t)) y p) q
      let Δ (t : ℝ) : F := ∫ z : Vec N, (H t (x' - z) - H t (x - z)) • A z
      let u : Vec N := d⁻¹ • (x' - x)
      let v : Vec N := ‖p‖⁻¹ • p
      let w : Vec N := ‖q‖⁻¹ • q
      let U : ℝ := ∫ z : Vec N,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) v) w‖ * ‖z‖ ^ a
      let Cshort : ℝ := (D : ℝ) * (K : ℝ) * ‖p‖ * ‖q‖
      let Clong : ℝ := (K : ℝ) * ‖p‖ * ‖q‖ * U
      IntegrableOn Δ (Ioc (0 : ℝ) 1) ∧
        ‖∫ t in Ioc (0 : ℝ) 1, Δ t‖ ≤ (2 * Cshort / a + 2 * Clong / (1 - a)) * d ^ a := by
  obtain ⟨D, hD⟩ := norm_heatHessian_increment_le_shortTime N α hα hα₁
  refine ⟨D, ?_⟩
  intro F _ _ _ K A hA_bdd hA x x' p q hd₀ hd₁ d a H Δ u v w U Cshort Clong
  have hd : 0 < d := hd₀
  have hδeq : dist x' x = d := (dist_eq_norm x' x).trans (norm_sub_rev x' x)
  have hδ : 0 < dist x' x := hδeq.symm ▸ hd
  have hne : x ≠ x' := by
    intro he
    simpa only [he, sub_self, norm_zero, lt_irrefl] using hd₀
  letI : Nontrivial (Vec N) := ⟨⟨x, x', hne⟩⟩
  have hN : 1 ≤ N := by
    by_contra hn
    have hz : N = 0 := by omega
    subst N
    exact hne (Subsingleton.elim _ _)
  have ha : 0 < a := by
    change 0 < (α : ℝ)
    exact_mod_cast hα
  have ha₁ : a < 1 := by
    change (α : ℝ) < 1
    exact_mod_cast hα₁
  let σ : ℝ := d ^ (2 : ℕ)
  have hσ : 0 < σ := pow_pos hd _
  have hσ₁ : σ ≤ 1 := by
    calc
      σ = d * d := pow_two d
      _ ≤ 1 * 1 := mul_le_mul hd₁.le hd₁.le hd.le zero_le_one
      _ = 1 := one_mul 1
  have hT : dist x' x ^ (2 : ℕ) ≤ (1 : ℝ) := by
    rw [hδeq]
    exact hσ₁

  have hnormal (r : Vec N) : ‖‖r‖⁻¹ • r‖ ≤ 1 := by
    by_cases hr : ‖r‖ = 0
    · rw [hr, inv_zero, zero_smul, norm_zero]
      exact zero_le_one
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
        inv_mul_cancel₀ hr]
  have hrestore (r : Vec N) : ‖r‖ • (‖r‖⁻¹ • r) = r := by
    by_cases hr : ‖r‖ = 0
    · rw [norm_eq_zero.mp hr]
      simp only [smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hdir (t : ℝ) (z : Vec N) :
      H t z = (‖p‖ * ‖q‖) * (fderiv ℝ (fderiv ℝ (heatKernel t)) z v) w := by
    calc
      H t z = (fderiv ℝ (fderiv ℝ (heatKernel t)) z (‖p‖ • v)) (‖q‖ • w) :=
        congrArg₂ (fun r s : Vec N => (fderiv ℝ (fderiv ℝ (heatKernel t)) z r) s)
          (hrestore p).symm (hrestore q).symm
      _ = _ := by
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
  let J (t : ℝ) : F := ∫ z : Vec N,
    (fderiv ℝ (fderiv ℝ (heatKernel t)) z v) w • (A (x' - z) - A (x - z))
  obtain ⟨B, hB⟩ := hA_bdd
  have hEq (t : ℝ) (ht : 0 < t) : Δ t = (‖p‖ * ‖q‖) • J t := by
    change (∫ z : Vec N, (H t (x' - z) - H t (x - z)) • A z) = _
    rw [unitTime_endpoint_eq_translated (unitTime_integrable_heatHessian_apply ht p q)
      (hA.continuous hα) hB x x']
    change (∫ z : Vec N, H t z • (A (x' - z) - A (x - z))) =
      (‖p‖ * ‖q‖) • J t
    calc
      _ = ∫ z : Vec N, (‖p‖ * ‖q‖) •
          ((fderiv ℝ (fderiv ℝ (heatKernel t)) z v) w •
            (A (x' - z) - A (x - z))) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          dsimp only
          rw [hdir t z, smul_smul]
      _ = _ := by rw [integral_smul]
  have hA_bdd : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B := ⟨B, hB⟩

  obtain ⟨Dint, hDint⟩ := integrableOn_heatHessian_shortTime_increment N hN α hα hα₁
  have hJ : IntegrableOn J (Ioc 0 σ) :=
    (hDint F K A hA x' x v w (hnormal p) (hnormal q) σ hσ).1
  have hshort : IntegrableOn Δ (Ioc 0 σ) := by
    let μ := (volume : Measure ℝ).restrict (Ioc 0 σ)
    let m : ℝ := ‖p‖ * ‖q‖
    have hJi : Integrable J μ := hJ
    have hscaled : Integrable (fun t => m • J t) μ :=
      (hJi.norm.const_mul ‖m‖).mono'
        (aestronglyMeasurable_const.smul hJi.aestronglyMeasurable)
        (Eventually.of_forall fun t => le_of_eq (norm_smul m (J t)))
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (hEq t ht.1).symm
  have hlong : IntegrableOn Δ (Ioc σ 1) := by
    simpa only [hδeq] using
      (integrableOn_heatHessian_endpoint_increment_of_longTime_upperIntegral
        α hα hα₁ K A hA_bdd hA x x' p q hδ hT).1
  have hAll : IntegrableOn Δ (Ioc 0 1) := by
    rw [← Ioc_union_Ioc_eq_Ioc hσ.le hσ₁]
    exact hshort.union hlong

  have hJbound (t : ℝ) (ht : 0 < t) :
      ‖J t‖ ≤ ((D : ℝ) * (K : ℝ)) * t ^ (a / 2 - 1) :=
    (hD F K A hA x' x v w (hnormal p) (hnormal q)).2 t ht
  have hm : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCshort : 0 ≤ Cshort := by
    dsimp only [Cshort]
    positivity
  have hshortBound : ∀ᵐ t ∂(volume.restrict (Ioc 0 σ)),
      ‖Δ t‖ ≤ Cshort * t ^ (a / 2 - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [hEq t ht.1, norm_smul, Real.norm_of_nonneg hm]
    calc
      _ ≤ (‖p‖ * ‖q‖) * (((D : ℝ) * (K : ℝ)) * t ^ (a / 2 - 1)) :=
        mul_le_mul_of_nonneg_left (hJbound t ht.1) hm
      _ = _ := by dsimp only [Cshort]; ring

  let L : ℝ := Clong * (2 / (1 - a)) * d ^ a
  have hlongBound : (∫ t in Ioc σ 1, ‖Δ t‖) ≤ L := by
    simpa only [hδeq] using
      integral_norm_heatHessian_endpoint_increment_le_longTime
        α hα hα₁ K A hA_bdd hA x x' p q hδ hT
  have hU : 0 ≤ U := integral_nonneg fun z =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hClong : 0 ≤ Clong :=
    mul_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) (norm_nonneg _)) hU
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hClong (div_nonneg (by norm_num) (sub_pos.mpr ha₁).le))
      (Real.rpow_nonneg hd.le _)
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hlongUpper :
      (∫⁻ t in Ioc σ 1, ENNReal.ofReal ‖Δ t‖) ≤ (Lnn : ℝ≥0∞) := by
    have hi : Integrable (fun t => ‖Δ t‖) (volume.restrict (Ioc σ 1)) :=
      (show Integrable Δ (volume.restrict (Ioc σ 1)) from hlong).norm
    have hn : 0 ≤ᵐ[volume.restrict (Ioc σ 1)] (fun t => ‖Δ t‖) :=
      Eventually.of_forall fun t => norm_nonneg (Δ t)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hlongBound

  have hpow : σ ^ (a / 2) = d ^ a := by
    have hσr : σ = d ^ (2 : ℝ) := by
      change d ^ (2 : ℕ) = d ^ (2 : ℝ)
      simpa only [Nat.cast_ofNat] using (Real.rpow_natCast d 2).symm
    rw [hσr, ← Real.rpow_mul hd.le, show (2 : ℝ) * (a / 2) = a by ring]
  have hNormBound :
      (∫ t in Ioc (0 : ℝ) 1, ‖Δ t‖) ≤
        (2 * Cshort / a + 2 * Clong / (1 - a)) * d ^ a := by
    calc
      _ ≤ Cshort * (σ ^ (a / 2) / (a / 2)) + (Lnn : ℝ) :=
        integral_norm_heat_increment_le_of_split_bounds
          Δ hσ hσ₁ ha hCshort Lnn hAll hshortBound hlongUpper
      _ = _ := by
        change Cshort * (σ ^ (a / 2) / (a / 2)) + Clong * (2 / (1 - a)) * d ^ a = _
        rw [hpow, div_eq_mul_inv (d ^ a) (a / 2), inv_div]
        ring
  exact ⟨hAll, (norm_integral_le_integral_norm Δ).trans hNormBound⟩

end Schauder
