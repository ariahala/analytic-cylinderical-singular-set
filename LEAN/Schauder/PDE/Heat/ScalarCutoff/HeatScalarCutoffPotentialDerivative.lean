import Schauder.PDE.Heat.Convolution.HeatScalarSourceValueSegment
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffTimeSegmentFubini
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffGradientPrimitiveHolder
import Schauder.PDE.Heat.Convolution.HeatPotentialSegmentDerivative

namespace Schauder

open MeasureTheory Set
open scoped NNReal ENNReal Interval

private theorem integrable_heatScalarCutoff_squareTime_value
    {n m : ℕ} [NeZero n] {S : Vec n → Vec m} {M : ℝ≥0}
    (hS : AEStronglyMeasurable S volume)
    (hM : ∀ᵐ y ∂volume, ‖S y‖ ≤ (M : ℝ)) (x : Vec n) :
    Integrable (fun s : ℝ =>
      (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let V (s : ℝ) := (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)
  change Integrable V ν
  letI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hmem : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  -- Use the unit-time profile for measurability, and only compare the two
  -- formulas at positive times.
  let Q (s : ℝ) (y : Vec n) :=
    (s⁻¹) ^ (Module.finrank ℝ (Vec n)) * heatKernel 1 (s⁻¹ • (x - y))
  have hprofile (s : ℝ) (hs : 0 < s) (y : Vec n) :
      heatKernel (s ^ 2) (x - y) = Q s y := by
    simp only [Q, heatKernel_eq_inv_sqrt_pow_mul_unit (pow_pos hs 2),
      Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_pow]
  have hunit : Continuous (heatKernel 1 : Vec n → ℝ) := by
    unfold heatKernel heatGaussian
    fun_prop
  have hinv : Measurable (fun p : ℝ × Vec n => p.1⁻¹) :=
    measurable_inv.comp measurable_fst
  have harg : Measurable (fun p : ℝ × Vec n => p.1⁻¹ • (x - p.2)) :=
    hinv.smul (measurable_const.sub measurable_snd)
  have hQ : Measurable (fun p : ℝ × Vec n => Q p.1 p.2) :=
    (hinv.pow_const _).mul (hunit.measurable.comp harg)
  have hprod : StronglyMeasurable (fun p : ℝ × Vec n => Q p.1 p.2 • hS.mk S p.2) :=
    hQ.stronglyMeasurable.smul (hS.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have hmodel : StronglyMeasurable (fun s : ℝ => ∫ y : Vec n, Q s y • hS.mk S y) :=
    hprod.integral_prod_right' (ν := (volume : Measure (Vec n)))
  have hweight : StronglyMeasurable (fun s : ℝ => 2 * s) :=
    (continuous_const.mul continuous_id).stronglyMeasurable
  have hV : AEStronglyMeasurable V ν := by
    refine (hweight.smul hmodel).aestronglyMeasurable.congr ?_
    filter_upwards [hmem] with s hs
    change (2 * s) • (∫ y : Vec n, Q s y • hS.mk S y) = V s
    apply congrArg (fun z : Vec m => (2 * s) • z)
    apply integral_congr_ae
    filter_upwards [hS.ae_eq_mk] with y hy
    rw [hprofile s hs.1 y, hy]
  let F (z : Vec n) := ‖heatKernel 1 z‖
  let J₀ := ∫ z : Vec n, F z
  have hJ₀ : 0 ≤ J₀ := integral_nonneg fun _ => norm_nonneg _
  -- Only a uniform mass bound is needed here; no normalization identity
  -- for the heat kernel is required.
  have hmass (s : ℝ) (hs : 0 < s) :
      (∫ z : Vec n, ‖heatKernel (s ^ 2) z‖) = J₀ := by
    let k := (s⁻¹) ^ Module.finrank ℝ (Vec n)
    have hsInv : 0 < s⁻¹ := inv_pos.mpr hs
    have hk : 0 < k := pow_pos hsInv _
    have hkernel (z : Vec n) :
        heatKernel (s ^ 2) z = k * heatKernel 1 (s⁻¹ • z) := by
      simp only [k, heatKernel_eq_inv_sqrt_pow_mul_unit (pow_pos hs 2),
        Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_pow]
    have hscale : (∫ z : Vec n, F (s⁻¹ • z)) = k⁻¹ * J₀ := by
      rw [Measure.integral_comp_smul] <;>
        simp [k, J₀, Real.norm_eq_abs, abs_pow, abs_of_pos hs, abs_of_pos hsInv,
          hs.ne', hsInv.ne', smul_eq_mul, inv_pow]
    calc
      _ = k * ∫ z : Vec n, F (s⁻¹ • z) := by
        simp_rw [hkernel, norm_mul, Real.norm_of_nonneg hk.le]
        change (∫ z : Vec n, k * F (s⁻¹ • z)) = k * ∫ z : Vec n, F (s⁻¹ • z)
        rw [integral_const_mul]
      _ = J₀ := by rw [hscale, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  have hbound : ∀ᵐ s ∂ν, ‖V s‖ ≤ 2 * ((M : ℝ) * J₀) := by
    filter_upwards [hmem] with s hs
    have ht : 0 < s ^ 2 := pow_pos hs.1 2
    obtain ⟨hI, hnorm⟩ := integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) x (heatKernel (s ^ 2)) (heatKernel_integrable ht)
    have hconv : ‖∫ y, heatKernel (s ^ 2) (x - y) • S y‖ ≤ (M : ℝ) * J₀ := by
      simpa only [hnorm, hmass s hs.1, mul_comm] using
        (integrable_and_norm_integral_smul_le_of_ae_bound hI hS hM).2
    have hs₂ : 0 ≤ 2 * s := mul_nonneg zero_le_two hs.1.le
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg hs₂]
    exact (mul_le_mul_of_nonneg_left hconv hs₂).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 zero_le_two)
        (mul_nonneg M.coe_nonneg hJ₀))
  exact (integrable_const (2 * ((M : ℝ) * J₀))).mono' hV hbound

/-- The scalar cutoff potential has the integrated directional gradient as
its Fréchet derivative. The gradient bounds are independent of the target
dimension and of the source. -/
theorem hasFDerivAt_heatScalarCutoff_squareTime_potential
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (S : Vec n → Vec m) (M : ℝ≥0),
      Integrable S volume → (∀ᵐ y ∂volume, ‖S y‖ ≤ (M : ℝ)) →
      ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x, HasFDerivAt
          (fun p => ∫ s in (0 : ℝ)..1,
            (2 * s) • (∫ y, heatKernel (s ^ 2) (p - y) • S y)) (G x) x) ∧
        (∀ x h, G x h = ∫ s in Ioc (0 : ℝ) 1,
          (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) h • S y)) ∧
        (∀ x, ‖G x‖ ≤ (↑(C * M) : ℝ)) ∧
        HolderOnWith (C * M) α G (Metric.ball 0 (3 / 4 : ℝ)) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have hα₀' : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα₁' : (α : ℝ) < 1 := by exact_mod_cast hα₁
  let b := Module.finBasis ℝ (Vec n)
  let c (i : Fin (Module.finrank ℝ (Vec n))) : Vec n →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  let K (i : Fin (Module.finrank ℝ (Vec n))) :=
    Classical.choose (norm_heatScalarCutoff_gradientPrimitive_sub_le_holder
      n (b i) hα₀' hα₁')
  have hK₀ (i : Fin (Module.finrank ℝ (Vec n))) : 0 ≤ K i :=
    (Classical.choose_spec (norm_heatScalarCutoff_gradientPrimitive_sub_le_holder
      n (b i) hα₀' hα₁')).1
  let A := ∑ i, K i * ‖c i‖
  let J := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  let B := 2 * J
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hK₀ i) (norm_nonneg _)
  have hB₀ : 0 ≤ B := mul_nonneg zero_le_two (integral_nonneg fun _ => norm_nonneg _)
  let C : ℝ≥0 := ⟨B + A, add_nonneg hB₀ hA₀⟩
  have hBC : B ≤ (C : ℝ) := le_add_of_nonneg_right hA₀
  have hAC : A ≤ (C : ℝ) := le_add_of_nonneg_left hB₀
  refine ⟨C, ?_⟩
  intro m S M hSint hM
  have hS := hSint.aestronglyMeasurable
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let D (x : Vec n) (s : ℝ) (h : Vec n) :=
    (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) h • S y)
  let U (x : Vec n) (h : Vec n) := ∫ s, D x s h ∂ν
  have hmem : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hspace (x : Vec n) {s : ℝ} (hs : 0 < s) (h : Vec n) :
      Integrable (fun y => fderiv ℝ (heatKernel (s ^ 2)) (x - y) h • S y) :=
    (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hS hM M.coe_nonneg (pow_pos hs 2) x h).1
  have hstrip : Ioo (0 : ℝ) 1 ∪ ({1} : Set ℝ) = Ioc 0 1 := by
    ext s
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro (hs | rfl)
      · exact ⟨hs.1, hs.2.le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    · intro hs
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact Or.inl ⟨hs.1, hlt⟩
      · exact Or.inr heq
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) ({1} : Set ℝ) :=
    Set.disjoint_left.2 fun _ hs ht => hs.2.ne (Set.mem_singleton_iff.mp ht)
  have hnull : (volume : Measure ℝ).restrict ({1} : Set ℝ) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  have htime (x h : Vec n) :
      Integrable (fun s => D x s h) ν ∧ ‖U x h‖ ≤ (B * (M : ℝ)) * ‖h‖ := by
    obtain ⟨hI, hnorm⟩ :=
      integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime hS hM x h
    change IntegrableOn (fun s => D x s h) (Ioo (0 : ℝ) 1) at hI
    change (∫ s in Ioo (0 : ℝ) 1, ‖D x s h‖) ≤ 2 * (M : ℝ) * ‖h‖ * J at hnorm
    have hend : IntegrableOn (fun s => D x s h) ({1} : Set ℝ) := by
      simp [IntegrableOn, hnull]
    refine ⟨?_, ?_⟩
    · change IntegrableOn (fun s => D x s h) (Ioc (0 : ℝ) 1)
      rw [← hstrip]
      exact hI.union hend
    · calc
        ‖U x h‖ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖D x s h‖ :=
          norm_integral_le_integral_norm (fun s => D x s h)
        _ = ∫ s in Ioo (0 : ℝ) 1, ‖D x s h‖ := by
          rw [← hstrip, setIntegral_union hdisj (measurableSet_singleton (1 : ℝ))
            hI.norm hend.norm, hnull, integral_zero_measure, add_zero]
        _ ≤ 2 * (M : ℝ) * ‖h‖ * J := hnorm
        _ = (B * (M : ℝ)) * ‖h‖ := by dsimp only [B]; ring
  let L (x : Vec n) : Vec n →ₗ[ℝ] Vec m :=
    { toFun := U x
      map_add' := fun u v => by
        calc
          U x (u + v) = ∫ s, (D x s u + D x s v) ∂ν := by
            apply integral_congr_ae
            filter_upwards [hmem] with s hs
            simp only [D, map_add, add_smul]
            rw [integral_add (hspace x hs.1 u) (hspace x hs.1 v), smul_add]
          _ = U x u + U x v := integral_add (htime x u).1 (htime x v).1
      map_smul' := fun a u => by
        change U x (a • u) = a • U x u
        calc
          U x (a • u) = ∫ s, a • D x s u ∂ν := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall fun s => ?_
            have hsmul (y : Vec n) :
                fderiv ℝ (heatKernel (s ^ 2)) (x - y) (a • u) • S y =
                  a • (fderiv ℝ (heatKernel (s ^ 2)) (x - y) u • S y) := by
              rw [map_smul, smul_eq_mul, mul_smul]
            simp only [D, hsmul, integral_smul, smul_comm (2 * s) a]
          _ = a • U x u := integral_smul a _ }
  let G (x : Vec n) : Vec n →L[ℝ] Vec m :=
    (L x).mkContinuous (B * (M : ℝ)) (fun h => (htime x h).2)
  have hG_eval (x h : Vec n) : G x h = U x h := rfl
  have hCM₀ : 0 ≤ (↑(C * M) : ℝ) := (C * M).coe_nonneg
  have hGnorm (x : Vec n) : ‖G x‖ ≤ (↑(C * M) : ℝ) := by
    apply (G x).opNorm_le_bound hCM₀
    intro h
    rw [hG_eval, NNReal.coe_mul]
    exact (htime x h).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC M.coe_nonneg)
        (norm_nonneg _))
  have hinc (x y : Vec n) :
      ‖G x - G y‖ ≤ (↑(C * M) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    let T := G x - G y
    have hTb (i : Fin (Module.finrank ℝ (Vec n))) :
        ‖T (b i)‖ ≤ K i * (M : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
      (Classical.choose_spec (norm_heatScalarCutoff_gradientPrimitive_sub_le_holder
        n (b i) hα₀' hα₁')).2 hS hM x y
    apply T.opNorm_le_bound
      (mul_nonneg hCM₀ (Real.rpow_nonneg (norm_nonneg _) _))
    intro u
    have hcoord (i : Fin (Module.finrank ℝ (Vec n))) :
        ‖b.repr u i‖ ≤ ‖c i‖ * ‖u‖ :=
      (c i).le_opNorm u
    have hexpand : T u = ∑ i, b.repr u i • T (b i) := by
      calc
        T u = T (∑ i, b.repr u i • b i) := congrArg T (b.sum_repr u).symm
        _ = _ := by simp only [map_sum, map_smul]
    rw [hexpand]
    calc
      _ ≤ ∑ i, ‖b.repr u i • T (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖c i‖ * ‖u‖) * (K i * (M : ℝ) * ‖x - y‖ ^ (α : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hcoord i) (hTb i) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = A * (M : ℝ) * ‖x - y‖ ^ (α : ℝ) * ‖u‖ := by
        simp only [A, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (↑(C * M) : ℝ) * ‖x - y‖ ^ (α : ℝ) * ‖u‖ := by
        rw [NNReal.coe_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC M.coe_nonneg)
            (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  have hHolder : HolderWith (C * M) α G := by
    intro x y
    simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ hα₀'.le,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    have hdist :
        (nndist (G x) (G y) : ℝ) ≤
          (((C * M) * nndist x y ^ (α : ℝ) : ℝ≥0) : ℝ) := by
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm] using hinc x y
    exact_mod_cast hdist
  have hcont : Continuous G := by
    apply hHolder.continuous
    first
    | exact hα₀.ne'
    | exact hα₀
  let V (x : Vec n) (s : ℝ) :=
    (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)
  let P (x : Vec n) := ∫ s, V x s ∂ν
  have hseg (x y : Vec n) :
      P y - P x = ∫ θ in (0 : ℝ)..1, G (x + θ • (y - x)) (y - x) := by
    let d := y - x
    have hfixed (s : ℝ) (hs : 0 < s) :
        V y s - V x s = ∫ θ, D (x + θ • d) s d ∂ν := by
      change (2 * s) • (∫ z, heatKernel (s ^ 2) (y - z) • S z) -
        (2 * s) • (∫ z, heatKernel (s ^ 2) (x - z) • S z) = _
      rw [← smul_sub, integral_heatKernel_scalarSource_sub_eq_gradient_segment
        (pow_pos hs 2) x y M S hS hM, intervalIntegral.integral_of_le zero_le_one]
      exact (integral_smul (2 * s) _).symm
    calc
      P y - P x = ∫ s, (V y s - V x s) ∂ν :=
        (integral_sub (integrable_heatScalarCutoff_squareTime_value hS hM y)
          (integrable_heatScalarCutoff_squareTime_value hS hM x)).symm
      _ = ∫ s, (∫ θ, D (x + θ • d) s d ∂ν) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hmem] with s hs
        exact hfixed s hs.1
      _ = ∫ θ, U (x + θ • d) d ∂ν :=
        (integrable_and_swap_heatScalarCutoff_squareTime_gradient_segment hS hM x y).2
      _ = ∫ θ, G (x + θ • d) d ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ =>
          (hG_eval (x + θ • d) d).symm)
      _ = ∫ θ in (0 : ℝ)..1, G (x + θ • d) d :=
        (intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm
  refine ⟨G, ?_, hG_eval, hGnorm, ?_⟩
  · intro x
    have hx : HasFDerivAt P (G x) x :=
      hasFDerivAt_of_unitSegment_integral_eq_sub n m univ isOpen_univ P G
        hcont.continuousOn (fun a _ b _ => hseg a b) (mem_univ x)
    simpa only [P, V, ν, intervalIntegral.integral_of_le zero_le_one] using hx
  · intro x _ y _
    exact hHolder x y

end Schauder
