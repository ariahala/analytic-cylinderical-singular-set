import Schauder.PDE.Heat.Kernel.HeatGradientMomentScaling
import Schauder.PDE.Heat.Kernel.GaussianCancellation
import Schauder.PDE.Heat.Representation.WeakDivergencePositiveTimeRepresentation

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff

private theorem contDiff_one_heatGaussian (N : ℕ) :
    ContDiff ℝ 1 (heatGaussian : Vec N → ℝ) := by
  change ContDiff ℝ 1 (fun y : Vec N => Real.exp (-(‖y‖ ^ 2) / 4))
  have hsq : ContDiff ℝ 1 (fun y : Vec N => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.contDiff_exp.comp (hsq.neg.div_const 4)

private theorem integrable_norm_fderiv_heatGaussian (N : ℕ) :
    Integrable (fun y : Vec N => ‖fderiv ℝ heatGaussian y‖) := by
  have hcont := (contDiff_one_heatGaussian N).continuous_fderiv one_ne_zero
  rcases subsingleton_or_nontrivial (Vec N) with hsub | hnt
  · let : Subsingleton (Vec N) := hsub
    have hz (y : Vec N) : fderiv ℝ heatGaussian y = 0 := by
      ext v
      simp only [Subsingleton.elim v (0 : Vec N), map_zero]
    simp [hz]
  · let : Nontrivial (Vec N) := hnt
    let b : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    have hcoord (v : Vec N) (i : Fin N) : ‖b.toBasis.repr v i‖ ≤ ‖v‖ := by
      change ‖b.repr v i‖ ≤ ‖v‖
      rw [b.repr_apply_apply]
      simpa only [b.orthonormal.norm_eq_one i, one_mul] using
        (norm_inner_le_norm (𝕜 := ℝ) (b i) v)
    have hi (i : Fin N) : Integrable (fun y : Vec N => ‖fderiv ℝ heatGaussian y (b i)‖) := by
      have h := integrable_heatGaussian_gradient_moment (s := 0) le_rfl (b i)
      simpa only [Real.rpow_zero, mul_one] using h.norm
    have hsum : Integrable (fun y : Vec N => ∑ i : Fin N, ‖fderiv ℝ heatGaussian y (b i)‖) :=
      integrable_finsetSum _ fun i _ => hi i
    refine hsum.mono' hcont.norm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    let L := fderiv ℝ heatGaussian y
    change ‖L‖ ≤ ∑ i : Fin N, ‖L (b i)‖
    refine ContinuousLinearMap.opNorm_le_bound L
      (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
    calc
      ‖L v‖ = ‖∑ i : Fin N, L (b.toBasis.repr v i • b.toBasis i)‖ := by
        rw [← _root_.map_sum, b.toBasis.sum_repr]
      _ ≤ ∑ i : Fin N, ‖L (b.toBasis.repr v i • b.toBasis i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ‖v‖ * ‖L (b i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖L (b.toBasis.repr v i • b i)‖ ≤ _
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (hcoord v i) (norm_nonneg _)
      _ = (∑ i : Fin N, ‖L (b i)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

private theorem continuous_integrable_heatKernel_gradient {N : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : Vec N => fderiv ℝ (heatKernel t) y) ∧
      Integrable (fun y : Vec N => ‖fderiv ℝ (heatKernel t) y‖) := by
  let a : ℝ := (Real.sqrt t)⁻¹
  let c : ℝ := ((Real.sqrt t ^ N) * (∫ y : Vec N, heatGaussian y))⁻¹
  let D : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 ht)
  have hD (y : Vec N) : D y = a • y := rfl
  have hg := contDiff_one_heatGaussian N
  have hgc := hg.continuous_fderiv one_ne_zero
  have hgrad (y : Vec N) :
      fderiv ℝ (heatKernel t) y = (c * a) • fderiv ℝ heatGaussian (D y) := by
    have hd := ((hg.differentiable (by norm_num) (D y)).hasFDerivAt.comp y
      D.hasFDerivAt).const_mul c
    change HasFDerivAt (fun z : Vec N => c * heatGaussian (D z)) _ y at hd
    change fderiv ℝ (fun z : Vec N => c * heatGaussian (D z)) y = _
    rw [hd.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hD, map_smul, smul_smul]
  refine ⟨?_, ?_⟩
  · simp only [hgrad]
    have hc : Continuous (fun _ : Vec N => c * a) := continuous_const
    have hcomp : Continuous (fun y : Vec N => fderiv ℝ heatGaussian (D y)) :=
      hgc.comp D.continuous
    exact hc.smul hcomp
  · let f (y : Vec N) := ‖fderiv ℝ heatGaussian y‖
    have hf : Integrable f := integrable_norm_fderiv_heatGaussian N
    have hnon (y : Vec N) : 0 ≤ f y := norm_nonneg _
    have hdil : Integrable (fun y : Vec N => f (a • y)) := by
      by_cases hz : (∫ y, f y) = 0
      · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnon) hf).mp hz
        have hnull : (volume : Measure (Vec N)) {y | f y ≠ 0} = 0 := ae_iff.mp hae
        have hopen : IsOpen {y | f y ≠ 0} :=
          (isClosed_eq hgc.norm continuous_const).isOpen_compl
        have hfzero (y : Vec N) : f y = 0 := by
          by_contra hy
          have hp := hopen.measure_pos (volume : Measure (Vec N)) ⟨y, hy⟩
          exact hp.ne' hnull
        have heq : (fun y : Vec N => f (a • y)) = f :=
          funext fun y => (hfzero (a • y)).trans (hfzero y).symm
        exact heq.symm ▸ hf
      · by_contra h
        have hzero := integral_undef h
        rw [integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N)))
          (f := f) (R := a) (hR := ha.le)] at hzero
        exact hz (by simpa [smul_eq_mul, mul_eq_zero, ha.ne'] using hzero)
    simp only [hgrad, norm_smul, hD]
    change Integrable (fun y : Vec N => ‖c * a‖ * f (a • y))
    exact hdil.const_mul ‖c * a‖

/-- A bounded continuous flux gives an integrable centered heat-gradient convolution,
with a bound given by the unit-time gradient moment and the component bounds. -/
theorem norm_heatKernel_divergence_convolution_le_bounded_flux
    {N M : ℕ} {t : ℝ} (ht : 0 < t) (x : Vec N) (e : Fin N → Vec N)
    (he : ∀ i, ‖e i‖ ≤ 1) (A : Fin N → Vec N → Vec M)
    (hA : ∀ i, Continuous (A i)) (B : Fin N → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hAB : ∀ i z, ‖A i z‖ ≤ B i) :
    Integrable (fun y : Vec N => ∑ i : Fin N,
      fderiv ℝ (heatKernel t) y (e i) • A i (x - y)) ∧
    ‖∫ y : Vec N, ∑ i : Fin N, fderiv ℝ (heatKernel t) y (e i) • A i (x - y)‖ ≤
      (Real.sqrt t)⁻¹ * (∫ y : Vec N, ‖fderiv ℝ (heatKernel 1) y‖) *
        ∑ i : Fin N, B i := by
  obtain ⟨hcont, hint⟩ := continuous_integrable_heatKernel_gradient (N := N) ht
  let G (y : Vec N) := ∑ i : Fin N, fderiv ℝ (heatKernel t) y (e i) • A i (x - y)
  let P (y : Vec N) := ‖fderiv ℝ (heatKernel t) y‖ * ∑ i : Fin N, B i
  have hP : Integrable P := hint.mul_const _
  have hGcont : Continuous G :=
    continuous_finsetSum _ fun i _ =>
      (hcont.clm_apply continuous_const).smul ((hA i).comp (continuous_const.sub continuous_id))
  have hbound (y : Vec N) : ‖G y‖ ≤ P y := by
    dsimp only [G, P]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    have hop : ‖fderiv ℝ (heatKernel t) y (e i)‖ ≤ ‖fderiv ℝ (heatKernel t) y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (he i)
          (norm_nonneg (fderiv ℝ (heatKernel t) y)))
    exact (mul_le_mul_of_nonneg_left (hAB i (x - y)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hop (hB i))
  have hG : Integrable G := hP.mono' hGcont.aestronglyMeasurable (ae_of_all _ hbound)
  have hscale :
      (∫ y : Vec N, ‖fderiv ℝ (heatKernel t) y‖) =
        (Real.sqrt t)⁻¹ * (∫ y : Vec N, ‖fderiv ℝ (heatKernel 1) y‖) := by
    simpa only [Real.rpow_zero, mul_one, zero_sub, neg_div, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow] using
      integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit (N := N) ht 0 le_rfl
  refine ⟨hG, ?_⟩
  calc
    ‖∫ y, G y‖ ≤ ∫ y, ‖G y‖ := norm_integral_le_integral_norm G
    _ ≤ ∫ y, P y := integral_mono hG.norm hP hbound
    _ = _ := by
      dsimp only [P]
      rw [integral_mul_const, hscale]

end Schauder
