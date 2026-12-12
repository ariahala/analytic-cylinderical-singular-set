import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Schauder.PDE.Heat.Kernel.UnitGaussianHessianBound
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal

private theorem shortTime_holderWith_of_dist
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K α : ℝ≥0} {B : X → Y}
    (h : ∀ u v, dist (B u) (B v) ≤ (K : ℝ) * dist u v ^ (α : ℝ)) :
    HolderWith K α B := by
  intro u v
  rw [edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h u v)

private theorem shortTime_gaussian_contDiff (d : ℕ) :
    ContDiff ℝ 2 (heatGaussian : Vec d → ℝ) := by
  have hsq : ContDiff ℝ 2 (fun z : Vec d => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun z : Vec d => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  exact Real.contDiff_exp.comp harg

private theorem shortTime_gaussian_hessian_apply {d : ℕ} (z p q : Vec d) :
    (fderiv ℝ (fderiv ℝ heatGaussian) z p) q =
      fderiv ℝ (fun w : Vec d => fderiv ℝ heatGaussian w q) z p := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatGaussian : Vec d → ℝ)) :=
    (shortTime_gaussian_contDiff d).fderiv_right (by norm_num)
  have h := ((ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp z
    (hD.differentiable (by norm_num) z).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec d →L[ℝ] ℝ => L p) h).symm

private theorem shortTime_unit_hessian {d : ℕ} (z p q : Vec d) :
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) z p) q =
      (∫ w : Vec d, heatGaussian w)⁻¹ * (fderiv ℝ (fderiv ℝ heatGaussian) z p) q := by
  let c : ℝ := (∫ w : Vec d, heatGaussian w)⁻¹
  have hK : (heatKernel 1 : Vec d → ℝ) = fun w => c * heatGaussian w := by
    funext w
    simp only [heatKernel, c, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hG : Differentiable ℝ (heatGaussian : Vec d → ℝ) :=
    (shortTime_gaussian_contDiff d).differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) :=
    ((shortTime_gaussian_contDiff d).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have hfirst : fderiv ℝ (heatKernel 1 : Vec d → ℝ) =
      fun w => c • fderiv ℝ heatGaussian w := by
    rw [hK]
    funext w
    exact ((hG w).hasFDerivAt.const_mul c).fderiv
  have hz : HasFDerivAt (fun w : Vec d => c • fderiv ℝ heatGaussian w)
      (c • fderiv ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) z) z :=
    (hD z).hasFDerivAt.const_smul c
  rw [hfirst, hz.fderiv]
  simp only [smul_apply, smul_eq_mul, c]

private theorem shortTime_gaussian_hessian_integrable {d : ℕ} (p q : Vec d) :
    Integrable (fun z : Vec d => (fderiv ℝ (fderiv ℝ heatGaussian) z p) q) := by
  rcases subsingleton_or_nontrivial (Vec d) with h | h
  · letI := h
    simp [show q = 0 from Subsingleton.elim _ _]
  · letI := h
    simpa only [shortTime_gaussian_hessian_apply, Real.rpow_zero, mul_one] using
      integrable_heatGaussian_hessian_moment (s := 0) le_rfl q p

private theorem shortTime_gaussian_hessian_bound
    {d : ℕ} {α K C : ℝ≥0}
    (hC : ∀ (M : ℕ) (L : ℝ≥0) (G : Vec d → Vec M),
      (∃ B : ℝ, ∀ z, ‖G z‖ ≤ B) → HolderWith L α G → ∀ x p q : Vec d,
        ‖∫ z : Vec d, (fderiv ℝ (fderiv ℝ heatGaussian) z p) q • G (x - z)‖ ≤
          (C : ℝ) * (L : ℝ) * ‖p‖ * ‖q‖)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Vec d → F} (hB : HolderWith K α B) {M : ℝ} (hM : ∀ z, ‖B z‖ ≤ M)
    (p q : Vec d)
    (hI : Integrable (fun z => (fderiv ℝ (fderiv ℝ heatGaussian) z p) q • B z)) :
    ‖∫ z : Vec d, (fderiv ℝ (fderiv ℝ heatGaussian) z p) q • B z‖ ≤
      (C : ℝ) * (K : ℝ) * ‖p‖ * ‖q‖ := by
  let κ (z : Vec d) : ℝ := (fderiv ℝ (fderiv ℝ heatGaussian) z p) q
  let I : F := ∫ z, κ z • B z
  change ‖I‖ ≤ _
  by_cases hI₀ : I = 0
  · rw [hI₀, norm_zero]
    positivity
  have hnorm : ‖I‖ ≠ 0 := fun h => hI₀ (norm_eq_zero.mp h)
  obtain ⟨L, hL, hLI⟩ := exists_dual_vector ℝ I hnorm
  let e : Vec 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let P : F →L[ℝ] Vec 1 := L.smulRight e
  have hP (v : F) : ‖P v‖ ≤ ‖v‖ := by
    change ‖L v • e‖ ≤ ‖v‖
    rw [norm_smul, he, mul_one]
    simpa only [hL, one_mul] using L.le_opNorm v
  have hPI : ‖P I‖ = ‖I‖ := by
    have hLI' : L I = ‖I‖ := by simpa using hLI
    change ‖L I • e‖ = ‖I‖
    rw [norm_smul, he, mul_one, hLI', Real.norm_of_nonneg (norm_nonneg I)]
  -- The norming functional preserves the norm of I and does not increase the
  -- Hölder constant. Reflect the field to apply the convolution bound at zero.
  let G (z : Vec d) : Vec 1 := P (B (-z))
  have hG : HolderWith K α G := by
    apply shortTime_holderWith_of_dist
    intro u v
    rw [dist_eq_norm]
    change ‖P (B (-u)) - P (B (-v))‖ ≤ _
    rw [← map_sub]
    apply (hP _).trans
    simpa only [dist_eq_norm, neg_sub_neg, norm_sub_rev] using hB.dist_le (-u) (-v)
  have hbound := hC 1 K G ⟨M, fun z => (hP _).trans (hM (-z))⟩
    hG 0 p q
  have heq : (∫ z : Vec d, κ z • G (0 - z)) = P I := by
    change (∫ z : Vec d, κ z • P (B (-(0 - z)))) = P (∫ z, κ z • B z)
    simp only [zero_sub, neg_neg, ← map_smul]
    first
    | exact P.integral_comp_comm hI
    | exact (P.integral_comp_comm hI).symm
  change ‖∫ z : Vec d, κ z • G (0 - z)‖ ≤ _ at hbound
  rwa [heq, hPI] at hbound

private theorem shortTime_sqrt_rpow {t s : ℝ} (ht : 0 < t) :
    (Real.sqrt t) ^ s = t ^ (s / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  congr 1
  ring

private theorem shortTime_translated_dist {d : ℕ} (b u v : Vec d) {r : ℝ} (hr : 0 < r) :
    dist (b - r • u) (b - r • v) = r * dist u v := by
  simp only [dist_eq_norm]
  rw [show b - r • u - (b - r • v) = -(r • (u - v)) by module,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

private theorem shortTime_dilation
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Vec d → F} (hg : Integrable g) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : Vec d => g (r⁻¹ • z)) ∧
      (∫ z : Vec d, g (r⁻¹ • z)) = (r ^ d) • (∫ w : Vec d, g w) := by
  let b : ℝ := r⁻¹
  have hb : 0 < b := inv_pos.mpr hr
  have hd : Module.finrank ℝ (Vec d) = d := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
    simp
  change Integrable (fun z : Vec d => g (b • z)) ∧
    (∫ z : Vec d, g (b • z)) = r ^ d • (∫ w : Vec d, g w)
  constructor
  · first
    | rw [integrable_comp_smul_iff] <;> assumption
    | exact (integrable_comp_smul_iff (μ := volume) hb.ne').2 hg
    | exact (integrable_comp_smul_iff (μ := volume) g hb.ne').2 hg
    | exact (integrable_comp_smul_iff (μ := volume) (f := g) hb.ne').2 hg
    | exact (integrable_comp_smul_iff (μ := volume) g b hb.ne').2 hg
    | exact (Measure.integrable_comp_smul_iff (μ := volume) g hb.ne').2 hg
  · have habs : |b ^ d| = b ^ d := abs_of_pos (pow_pos hb d)
    rw [Measure.integral_comp_smul (volume : Measure (Vec d)) g b]
    simp only [hd, habs, Real.norm_eq_abs, abs_of_pos hb, zpow_neg, zpow_natCast,
      one_div, inv_pow, b, inv_inv, abs_of_pos (pow_pos hr d)]

/-- Pointwise control of the short-time heat Hessian increment, with a
measurable extension by zero to nonpositive times. -/
theorem norm_heatHessian_increment_le_shortTime
    (d : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (H : ℝ≥0) (A : Vec d → F), HolderWith H α A →
      ∀ (x y p q : Vec d), ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
      let J (t : ℝ) := ∫ z : Vec d,
        (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))
      StronglyMeasurable ((Ioi (0 : ℝ)).indicator J) ∧
        ∀ t > 0, ‖J t‖ ≤ ((C : ℝ) * (H : ℝ)) * t ^ ((α : ℝ) / 2 - 1) := by
  obtain ⟨C₀, hC₀⟩ := norm_unitGaussian_hessian_convolution_le_holder d α hα hα₁
  let c : ℝ := (∫ w : Vec d, heatGaussian w)⁻¹
  let D : ℝ := |c| * ((C₀ : ℝ) * 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨⟨D, hD⟩, ?_⟩
  intro F _ _ _ H A hA x y p q hp hq
  dsimp only
  let J (t : ℝ) := ∫ z : Vec d,
    (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))

  let κ (z : Vec d) : ℝ := (fderiv ℝ (fderiv ℝ heatGaussian) z p) q
  let B (t : ℝ) (w : Vec d) : F :=
    A (x - Real.sqrt t • w) - A (y - Real.sqrt t • w)
  let I (t : ℝ) : F := ∫ w : Vec d, κ w • B t w
  have hκ : Integrable κ := shortTime_gaussian_hessian_integrable p q
  have hκc : Continuous κ := by
    have h := (shortTime_gaussian_contDiff d).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
    have h' : Continuous (fderiv ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ))) :=
      (h.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous
    exact ((ContinuousLinearMap.apply ℝ ℝ q).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) p).continuous.comp h'))
  have hAc : Continuous A := hA.continuous hα
  have hBc : Continuous (fun tw : ℝ × Vec d => B tw.1 tw.2) := by
    have hs : Continuous (fun tw : ℝ × Vec d => Real.sqrt tw.1 • tw.2) :=
      (Real.continuous_sqrt.comp continuous_fst).smul continuous_snd
    exact (hAc.comp (continuous_const.sub hs)).sub (hAc.comp (continuous_const.sub hs))
  let M : ℝ := (H : ℝ) * dist x y ^ (α : ℝ)
  have hM (t : ℝ) (w : Vec d) : ‖B t w‖ ≤ M := by
    have hdxy : dist (x - Real.sqrt t • w) (y - Real.sqrt t • w) = dist x y := by
      simp only [dist_eq_norm]
      rw [show x - Real.sqrt t • w - (y - Real.sqrt t • w) = x - y by abel]
    have hh := hA.dist_le (x - Real.sqrt t • w) (y - Real.sqrt t • w)
    rw [hdxy, dist_eq_norm] at hh
    exact hh
  have hslice (t : ℝ) : Continuous (fun w => κ w • B t w) :=
    hκc.smul (hBc.comp (continuous_const.prodMk continuous_id))
  have hdom (t : ℝ) (w : Vec d) : ‖κ w • B t w‖ ≤ M * ‖κ w‖ := by
    rw [norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t w) (norm_nonneg _)
  have hmajor : Integrable (fun w : Vec d => M * ‖κ w‖) :=
    hκ.norm.const_mul M
  have hI (t : ℝ) : Integrable (fun w => κ w • B t w) :=
    hmajor.mono' (hslice t).aestronglyMeasurable (Eventually.of_forall (hdom t))
  have hprod : Continuous (fun tw : ℝ × Vec d => κ tw.2 • B tw.1 tw.2) :=
    (hκc.comp continuous_snd).smul hBc
  have hIm : StronglyMeasurable I :=
    hprod.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))

  have hJ (t : ℝ) (ht : 0 < t) :
      Integrable (fun z : Vec d =>
        (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))) ∧
      J t = (t⁻¹ * c) • I t := by
    let r : ℝ := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.2 ht
    have hrz (z : Vec d) : r • (r⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    let g (w : Vec d) := κ w • B t w
    obtain ⟨hg, hchange⟩ := shortTime_dilation (g := g) (hI t) hr
    have heq (z : Vec d) :
        (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z)) =
          ((r⁻¹ ^ d * t⁻¹) * c) • g (r⁻¹ • z) := by
      rw [fderiv_fderiv_heatKernel_eq_scaled_unit ht, shortTime_unit_hessian]
      change ((r⁻¹ ^ d * t⁻¹) * (c * κ (r⁻¹ • z))) • (A (x - z) - A (y - z)) =
        ((r⁻¹ ^ d * t⁻¹) * c) • (κ (r⁻¹ • z) •
          (A (x - r • (r⁻¹ • z)) - A (y - r • (r⁻¹ • z))))
      rw [hrz, smul_smul, ← mul_assoc]
    have hspatial : Integrable (fun z : Vec d =>
        (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))) := by
      simp_rw [heq]
      let a : ℝ := (r⁻¹ ^ d * t⁻¹) * c
      have hg' : Integrable (fun z : Vec d => g (r⁻¹ • z)) := hg
      change Integrable (fun z : Vec d => a • g (r⁻¹ • z))
      refine (hg'.norm.const_mul ‖a‖).mono'
        (aestronglyMeasurable_const.smul hg'.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun z => le_of_eq (norm_smul a (g (r⁻¹ • z)))
    refine ⟨hspatial, ?_⟩
    change (∫ z : Vec d, (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q •
      (A (x - z) - A (y - z))) = _
    calc
      _ = ∫ z : Vec d, ((r⁻¹ ^ d * t⁻¹) * c) • g (r⁻¹ • z) :=
        integral_congr_ae (Eventually.of_forall heq)
      _ = (((r⁻¹ ^ d * t⁻¹) * c) * r ^ d) • I t := by
        change (∫ z : Vec d, ((r⁻¹ ^ d * t⁻¹) * c) • g (r⁻¹ • z)) =
          (((r⁻¹ ^ d * t⁻¹) * c) * r ^ d) • (∫ w : Vec d, g w)
        rw [integral_smul, hchange, smul_smul]
      _ = _ := by
        have hrpow : r⁻¹ ^ d * r ^ d = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
        rw [show ((r⁻¹ ^ d * t⁻¹) * c) * r ^ d =
          (r⁻¹ ^ d * r ^ d) * (t⁻¹ * c) by ring, hrpow, one_mul]

  have hbound (t : ℝ) (ht : 0 < t) :
      ‖J t‖ ≤ (D * (H : ℝ)) * t ^ ((α : ℝ) / 2 - 1) := by
    let r : ℝ := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.2 ht
    let K : ℝ≥0 := ⟨2 * (H : ℝ) * r ^ (α : ℝ), by positivity⟩
    have hB : HolderWith K α (B t) := by
      apply shortTime_holderWith_of_dist
      intro u v
      have htranslated (b : Vec d) :
          ‖A (b - r • u) - A (b - r • v)‖ ≤
            (H : ℝ) * (r ^ (α : ℝ) * dist u v ^ (α : ℝ)) := by
        calc
          _ = dist (A (b - r • u)) (A (b - r • v)) := (dist_eq_norm _ _).symm
          _ ≤ (H : ℝ) * dist (b - r • u) (b - r • v) ^ (α : ℝ) :=
            hA.dist_le _ _
          _ = _ := by rw [shortTime_translated_dist b u v hr,
                          Real.mul_rpow hr.le dist_nonneg]
      rw [dist_eq_norm (B t u) (B t v)]
      change ‖(A (x - r • u) - A (y - r • u)) -
        (A (x - r • v) - A (y - r • v))‖ ≤ _
      rw [show (A (x - r • u) - A (y - r • u)) - (A (x - r • v) - A (y - r • v)) =
        (A (x - r • u) - A (x - r • v)) - (A (y - r • u) - A (y - r • v)) by abel]
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ (H : ℝ) * (r ^ (α : ℝ) * dist u v ^ (α : ℝ)) +
            (H : ℝ) * (r ^ (α : ℝ) * dist u v ^ (α : ℝ)) :=
          add_le_add (htranslated x) (htranslated y)
        _ = (K : ℝ) * dist u v ^ (α : ℝ) := by
          change _ = (2 * (H : ℝ) * r ^ (α : ℝ)) * dist u v ^ (α : ℝ)
          ring
    have hIt : ‖I t‖ ≤ (C₀ : ℝ) * (K : ℝ) * ‖p‖ * ‖q‖ :=
      shortTime_gaussian_hessian_bound hC₀ hB (hM t) p q (hI t)
    have hIt' : ‖I t‖ ≤ (C₀ : ℝ) * (K : ℝ) := by
      calc
        _ ≤ _ := hIt
        _ ≤ ((C₀ : ℝ) * (K : ℝ) * 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_one, mul_one]
    have hpower : t⁻¹ * r ^ (α : ℝ) = t ^ ((α : ℝ) / 2 - 1) := by
      change t⁻¹ * (Real.sqrt t) ^ (α : ℝ) = t ^ ((α : ℝ) / 2 - 1)
      rw [shortTime_sqrt_rpow ht, Real.rpow_sub ht, Real.rpow_one,
        div_eq_mul_inv (t ^ ((α : ℝ) / 2)) t, mul_comm t⁻¹]
    rw [(hJ t ht).2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc
      _ ≤ (t⁻¹ * |c|) * ((C₀ : ℝ) * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hIt' (by positivity)
      _ = (D * (H : ℝ)) * (t⁻¹ * r ^ (α : ℝ)) := by
        change (t⁻¹ * |c|) * ((C₀ : ℝ) * (2 * (H : ℝ) * r ^ (α : ℝ))) =
          (|c| * ((C₀ : ℝ) * 2) * (H : ℝ)) * (t⁻¹ * r ^ (α : ℝ))
        ring
      _ = _ := by rw [hpower]

  have hJpos : StronglyMeasurable ((Ioi (0 : ℝ)).indicator J) := by
    let Jscaled (t : ℝ) : F := (t⁻¹ * c) • I t
    have hscalar : Measurable (fun t : ℝ => t⁻¹ * c) :=
      measurable_id.inv.mul measurable_const
    have hscaled : StronglyMeasurable Jscaled :=
      hscalar.stronglyMeasurable.smul hIm
    have heq : (Ioi (0 : ℝ)).indicator J = (Ioi (0 : ℝ)).indicator Jscaled := by
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simpa only [indicator_of_mem ht] using (hJ t ht).2
      · simp only [indicator_of_notMem ht]
    rw [heq]
    exact hscaled.indicator measurableSet_Ioi
  exact ⟨hJpos, hbound⟩

/-- The short-time integral of a directional heat Hessian increment is
absolutely integrable, with a Hölder bound uniform in the target space. -/
theorem integrableOn_heatHessian_shortTime_increment
    (d : ℕ) (_hd : 1 ≤ d) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (H : ℝ≥0) (A : Vec d → F), HolderWith H α A →
      ∀ (x y p q : Vec d), ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ∀ (T : ℝ), 0 < T →
      let J (t : ℝ) := ∫ z : Vec d,
        (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))
      IntegrableOn J (Ioc 0 T) ∧
        ‖∫ t in Ioc 0 T, J t‖ ≤ (C : ℝ) * (H : ℝ) * T ^ ((α : ℝ) / 2) := by
  obtain ⟨D, hD⟩ := norm_heatHessian_increment_le_shortTime d α hα hα₁
  have ha : 0 < (α : ℝ) := by exact_mod_cast hα
  refine ⟨⟨(2 / (α : ℝ)) * D, mul_nonneg (div_nonneg (by norm_num) ha.le) D.coe_nonneg⟩, ?_⟩
  intro F _ _ _ H A hA x y p q hp hq T hT
  dsimp only
  let J (t : ℝ) := ∫ z : Vec d,
    (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q • (A (x - z) - A (y - z))
  change IntegrableOn J (Ioc 0 T) ∧
    ‖∫ t in Ioc 0 T, J t‖ ≤ ((2 / (α : ℝ)) * (D : ℝ)) * (H : ℝ) * T ^ ((α : ℝ) / 2)
  obtain ⟨hJpos, hbound⟩ := hD F H A hA x y p q hp hq
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hJm : AEStronglyMeasurable J μ := by
    refine hJpos.aestronglyMeasurable.congr ?_
    filter_upwards [hmem] with t ht
    exact indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1) J
  have hvalue :
      (∫ t in Ioc (0 : ℝ) T, t ^ ((α : ℝ) / 2 - 1)) =
        (2 / (α : ℝ)) * T ^ ((α : ℝ) / 2) := by
    have h := heat_short_scale_integral ha (Real.sqrt_pos.2 hT)
    rw [Real.sq_sqrt hT.le, shortTime_sqrt_rpow hT] at h
    rwa [← intervalIntegral.integral_of_le hT.le]
  have hbase : Integrable (fun t : ℝ => t ^ ((α : ℝ) / 2 - 1)) μ := by
    by_contra hn
    change ¬ IntegrableOn (fun t : ℝ => t ^ ((α : ℝ) / 2 - 1)) (Ioc 0 T) at hn
    rw [integral_undef hn] at hvalue
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) ha)
      (Real.rpow_pos_of_pos hT _))) hvalue.symm
  have hmaj := hbase.const_mul (D * (H : ℝ))
  have hle : ∀ᵐ t ∂μ, ‖J t‖ ≤ (D * (H : ℝ)) * t ^ ((α : ℝ) / 2 - 1) := by
    filter_upwards [hmem] with t ht
    exact hbound t ht.1
  have hJi : Integrable J μ := hmaj.mono' hJm hle
  refine ⟨hJi, ?_⟩
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) T, ‖J t‖ := norm_integral_le_integral_norm J
    _ ≤ ∫ t in Ioc (0 : ℝ) T, (D * (H : ℝ)) * t ^ ((α : ℝ) / 2 - 1) :=
      integral_mono_ae hJi.norm hmaj hle
    _ = _ := by rw [integral_const_mul, hvalue]; ring

/-- A directional heat-kernel Hessian is integrable at each positive scale. -/
theorem integrable_heatKernel_directional_hessian {d : ℕ} {t : ℝ}
    (ht : 0 < t) (p q : Vec d) :
    Integrable (fun z : Vec d => (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q) := by
  let r := Real.sqrt t
  let c : ℝ := (∫ w : Vec d, heatGaussian w)⁻¹
  let k (z : Vec d) : ℝ := (fderiv ℝ (fderiv ℝ heatGaussian) z p) q
  have hk : Integrable k := shortTime_gaussian_hessian_integrable p q
  obtain ⟨hint, _⟩ := shortTime_dilation hk (Real.sqrt_pos.2 ht)
  refine (hint.const_mul ((r⁻¹ ^ d * t⁻¹) * c)).congr (Eventually.of_forall ?_)
  intro z
  change ((r⁻¹ ^ d * t⁻¹) * c) * k (r⁻¹ • z) =
    (fderiv ℝ (fderiv ℝ (heatKernel t)) z p) q
  rw [fderiv_fderiv_heatKernel_eq_scaled_unit ht, shortTime_unit_hessian]
  simp only [r, c, k, mul_assoc]

end Schauder
