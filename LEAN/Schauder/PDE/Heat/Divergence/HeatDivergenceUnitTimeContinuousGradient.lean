import Schauder.PDE.Heat.Hessian.HeatHessianFluxLinearMap
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeHolder

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators NNReal

-- Only directions for which the integral can be nonzero need a majorant.
-- The directions admitting an integrable majorant form a finite-dimensional
-- subspace, on which a finite basis gives a uniform unit-ball bound.
private theorem exists_unitBall_bound_directional_moment {n : ℕ}
    (α : ℝ≥0) (M : Vec n → Vec n →ₗ[ℝ] ℝ) :
    ∃ B : ℝ, ∀ d : Vec n, ‖d‖ ≤ 1 →
      (∫ z : Vec n, ‖M z d‖ * ‖z‖ ^ (α : ℝ)) ≤ B := by
  classical
  let T : Vec n →ₗ[ℝ] (Vec n → ℝ) :=
    { toFun := fun d z => ‖z‖ ^ (α : ℝ) * M z d
      map_add' := fun d d' => by
        funext z
        simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun r d => by
        funext z
        simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  have hmoment (d z : Vec n) :
      ‖T d z‖ = ‖M z d‖ * ‖z‖ ^ (α : ℝ) := by
    change ‖‖z‖ ^ (α : ℝ) * M z d‖ = _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), mul_comm]
  let P : Submodule ℝ (Vec n) :=
    { carrier := {d | ∃ f : Vec n → ℝ, Integrable f ∧
          ∀ᵐ z ∂(volume : Measure (Vec n)), ‖T d z‖ ≤ f z}
      zero_mem' := by
        refine ⟨fun _ => 0, by simp, ae_of_all _ fun z => ?_⟩
        simp only [map_zero, Pi.zero_apply, norm_zero, le_refl]
      add_mem' := by
        rintro d d' ⟨f, hf, hfd⟩ ⟨g, hg, hgd⟩
        refine ⟨fun z => f z + g z, hf.add hg, ?_⟩
        filter_upwards [hfd, hgd] with z hz hz'
        change ‖T (d + d') z‖ ≤ f z + g z
        rw [map_add, Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add hz hz')
      smul_mem' := by
        rintro r d ⟨f, hf, hfd⟩
        refine ⟨fun z => ‖r‖ * f z, hf.const_mul _, ?_⟩
        filter_upwards [hfd] with z hz
        change ‖T (r • d) z‖ ≤ ‖r‖ * f z
        rw [map_smul, Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg r) }
  let ι := Fin (Module.finrank ℝ P)
  let b : Module.Basis ι ℝ P := Module.finBasis ℝ P
  have hb (j : ι) : ∃ f : Vec n → ℝ, Integrable f ∧
      ∀ᵐ z ∂(volume : Measure (Vec n)), ‖T (b j : Vec n) z‖ ≤ f z :=
    (b j).property
  choose f hfi hf using hb
  let c (j : ι) : P →L[ℝ] ℝ :=
    { toLinearMap := b.coord j
      cont := (b.coord j).continuous_of_finiteDimensional }
  have hf₀ (j : ι) : 0 ≤ ∫ z, f j z :=
    integral_nonneg_of_ae ((hf j).mono fun z hz => (norm_nonneg _).trans hz)
  let B : ℝ := ∑ j : ι, ‖c j‖ * (∫ z, f j z)
  have hB₀ : 0 ≤ B :=
    Finset.sum_nonneg fun j _ => mul_nonneg (c j).opNorm_nonneg (hf₀ j)
  refine ⟨B, fun d hd => ?_⟩
  simp_rw [← hmoment]
  by_cases hi : Integrable (fun z => ‖T d z‖)
  · have hdP : d ∈ P := ⟨fun z => ‖T d z‖, hi, ae_of_all _ fun _ => le_rfl⟩
    let p : P := ⟨d, hdP⟩
    have hcoeff (j : ι) : ‖b.repr p j‖ ≤ ‖c j‖ := by
      calc
        ‖b.repr p j‖ = ‖c j p‖ := rfl
        _ ≤ ‖c j‖ * ‖p‖ := (c j).le_opNorm p
        _ ≤ ‖c j‖ * 1 := mul_le_mul_of_nonneg_left hd (c j).opNorm_nonneg
        _ = ‖c j‖ := mul_one _
    have hrepr (z : Vec n) :
        T d z = ∑ j : ι, b.repr p j * T (b j : Vec n) z := by
      let ev : P →ₗ[ℝ] ℝ := (‖z‖ ^ (α : ℝ)) • (M z).comp P.subtype
      have he := congrArg (fun q : P => ev q) (b.sum_repr p)
      simp only [map_sum, map_smul, smul_eq_mul] at he
      exact he.symm
    have hmajor (s : Finset ι) :
        Integrable (fun z => ∑ j ∈ s, ‖c j‖ * f j z) ∧
        (∫ z, ∑ j ∈ s, ‖c j‖ * f j z) =
          ∑ j ∈ s, ‖c j‖ * (∫ z, f j z) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have hj' := (hfi j).const_mul ‖c j‖
        simp only [Finset.sum_insert hj]
        refine ⟨hj'.add ih.1, ?_⟩
        rw [integral_add hj' ih.1, integral_const_mul, ih.2]
    have hall : ∀ᵐ z ∂(volume : Measure (Vec n)), ∀ j : ι,
        ‖T (b j : Vec n) z‖ ≤ f j z := ae_all_iff.2 hf
    have hle : ∀ᵐ z ∂(volume : Measure (Vec n)),
        ‖T d z‖ ≤ ∑ j : ι, ‖c j‖ * f j z := by
      filter_upwards [hall] with z hz
      rw [hrepr z]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hcoeff j) ((norm_nonneg _).trans (hz j)))
    exact (integral_mono_ae hi (hmajor Finset.univ).1 hle).trans_eq
      (hmajor Finset.univ).2
  · rw [integral_undef hi]
    exact hB₀

private theorem unitBall_sup_bounds {n : ℕ} (F : Vec n → ℝ)
    (hB : ∃ B : ℝ, ∀ d : Vec n, ‖d‖ ≤ 1 → F d ≤ B)
    (hzero : 0 ≤ F 0) :
    let C := sSup {r : ℝ | ∃ d : Vec n, ‖d‖ ≤ 1 ∧ r = F d}
    0 ≤ C ∧ ∀ d : Vec n, ‖d‖ ≤ 1 → F d ≤ C := by
  intro C
  obtain ⟨B, hB⟩ := hB
  have hb : BddAbove {r : ℝ | ∃ d : Vec n, ‖d‖ ≤ 1 ∧ r = F d} :=
    ⟨B, by rintro r ⟨d, hd, rfl⟩; exact hB d hd⟩
  have hle (d : Vec n) (hd : ‖d‖ ≤ 1) : F d ≤ C :=
    le_csSup hb ⟨d, hd, rfl⟩
  exact ⟨hzero.trans (hle 0 (by simp)), hle⟩

private theorem linearMap_bound_of_unit_directions {n m : ℕ}
    (L : Vec n →ₗ[ℝ] Vec m) {C : ℝ}
    (h : ∀ d : Vec n, ‖d‖ = 1 → ‖L d‖ ≤ C) :
    ∀ d : Vec n, ‖L d‖ ≤ C * ‖d‖ := by
  intro d
  by_cases hd : d = 0
  · simp only [hd, map_zero, norm_zero, mul_zero, le_refl]
  · have hdn : ‖d‖ ≠ 0 := fun hn => hd (norm_eq_zero.mp hn)
    let p : Vec n := ‖d‖⁻¹ • d
    have hp : ‖p‖ = 1 := by
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
        inv_mul_cancel₀ hdn]
    have hdp : ‖d‖ • p = d := by
      dsimp only [p]
      rw [smul_smul, mul_inv_cancel₀ hdn, one_smul]
    calc
      ‖L d‖ = ‖L (‖d‖ • p)‖ := congrArg (fun z : Vec n => ‖L z‖) hdp.symm
      _ = ‖d‖ * ‖L p‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg d)]
      _ ≤ ‖d‖ * C := mul_le_mul_of_nonneg_left (h p hp) (norm_nonneg d)
      _ = C * ‖d‖ := mul_comm _ _

/-- The ordinary unit-time Hessian integrals of a bounded Hölder flux define
a field of continuous linear maps. The operator coefficients are the suprema
over unit-ball directions of the summed single-point and increment coefficients. -/
theorem exists_heatDivergence_unitTime_continuousGradient {n m : ℕ}
    (α K Ba : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) (e : Fin n → Vec n)
    (A : Fin n → Vec n → Vec m) (hA : ∀ i, HolderWith K α (A i))
    (hBa : ∀ i z, ‖A i z‖ ≤ (Ba : ℝ)) :
    ∃ D : ℝ≥0,
      let a : ℝ := α
      let S (d : Vec n) (i : Fin n) : ℝ :=
        ((K : ℝ) * (∫ z : Vec n,
          ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z d) (e i)‖ * ‖z‖ ^ a)) * (2 / a)
      let U (u d : Vec n) (i : Fin n) : ℝ :=
        ∫ z : Vec n,
          ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) d)
            (‖e i‖⁻¹ • e i)‖ * ‖z‖ ^ a
      let I (u d : Vec n) (i : Fin n) : ℝ :=
        2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
          2 * ((K : ℝ) * ‖e i‖ * U u d i) / (1 - a)
      let C₀ : ℝ := sSup {r : ℝ | ∃ d : Vec n, ‖d‖ ≤ 1 ∧ r = ∑ i, S d i}
      let C₁ (x y : Vec n) : ℝ := sSup {r : ℝ | ∃ d : Vec n, ‖d‖ ≤ 1 ∧
        r = ∑ i, I (‖x - y‖⁻¹ • (y - x)) d i}
      ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x d, G x d =
          ∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1, ∫ z : Vec n,
            (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) d) (e i) • A i z) ∧
        (∀ x, ‖G x‖ ≤ C₀) ∧
        (∀ x y, 0 < ‖x - y‖ → ‖x - y‖ < 1 →
          ‖G x - G y‖ ≤ C₁ x y * ‖x - y‖ ^ (α : ℝ)) := by
  obtain ⟨D, hD⟩ := integrableOn_and_norm_setIntegral_heatHessian_increment_unitTime
    n α hα hα₁
  refine ⟨D, ?_⟩
  intro a S U I C₀ C₁
  have ha : 0 < a := by exact_mod_cast hα
  have ha₁ : a < 1 := by exact_mod_cast hα₁
  have ha' : 0 ≤ 1 - a := sub_nonneg.mpr ha₁.le
  have hmoment₀ (d : Vec n) (i : Fin n) :
      0 ≤ (∫ z : Vec n,
        ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z d) (e i)‖ * ‖z‖ ^ a) :=
    integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hU₀ (u d : Vec n) (i : Fin n) : 0 ≤ U u d i :=
    integral_nonneg fun z => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hS₀ (d : Vec n) (i : Fin n) : 0 ≤ S d i :=
    mul_nonneg (mul_nonneg K.coe_nonneg (hmoment₀ d i)) (div_nonneg (by norm_num) ha.le)
  have hI₀ (u d : Vec n) (i : Fin n) : 0 ≤ I u d i :=
    add_nonneg
      (div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg D.coe_nonneg K.coe_nonneg) (norm_nonneg _))) ha.le)
      (div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) (hU₀ u d i))) ha')
  have hSbdd : ∃ B : ℝ, ∀ d : Vec n, ‖d‖ ≤ 1 → (∑ i, S d i) ≤ B := by
    have hb (i : Fin n) := exists_unitBall_bound_directional_moment α (fun z : Vec n =>
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp
        (fderiv ℝ (fderiv ℝ (heatKernel 1)) z)).toLinearMap)
    choose B hB using hb
    refine ⟨∑ i, ((K : ℝ) * B i) * (2 / a), fun d hd => ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB i d hd) K.coe_nonneg) (div_nonneg (by norm_num) ha.le)
  have hIbdd (u : Vec n) : ∃ B : ℝ, ∀ d : Vec n, ‖d‖ ≤ 1 → (∑ i, I u d i) ≤ B := by
    have hb (i : Fin n) := exists_unitBall_bound_directional_moment α (fun z : Vec n =>
      ((ContinuousLinearMap.apply ℝ ℝ (‖e i‖⁻¹ • e i)).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u)).toLinearMap)
    choose B hB using hb
    refine ⟨∑ i, (2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
      2 * ((K : ℝ) * ‖e i‖ * B i) / (1 - a)), fun d hd => ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    change 2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
      2 * ((K : ℝ) * ‖e i‖ * U u d i) / (1 - a) ≤
      2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
      2 * ((K : ℝ) * ‖e i‖ * B i) / (1 - a)
    exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB i d hd)
        (mul_nonneg K.coe_nonneg (norm_nonneg (e i)))) (by norm_num)) ha')
  have hC₀ : 0 ≤ C₀ ∧ ∀ d : Vec n, ‖d‖ ≤ 1 → (∑ i, S d i) ≤ C₀ :=
    unitBall_sup_bounds (fun d => ∑ i, S d i) hSbdd
      (Finset.sum_nonneg fun i _ => hS₀ 0 i)
  have hC₁ (x y : Vec n) : 0 ≤ C₁ x y ∧ ∀ d : Vec n, ‖d‖ ≤ 1 →
      (∑ i, I (‖x - y‖⁻¹ • (y - x)) d i) ≤ C₁ x y :=
    unitBall_sup_bounds (fun d => ∑ i, I (‖x - y‖⁻¹ • (y - x)) d i) (hIbdd _)
      (Finset.sum_nonneg fun i _ => hI₀ _ 0 i)
  obtain ⟨L, hL⟩ := exists_linearMap_integral_heatHessian_flux α K Ba hα hα₁ e A hA hBa
  let H (t : ℝ) (w d b : Vec n) := (fderiv ℝ (fderiv ℝ (heatKernel t)) w d) b
  let F (i : Fin n) (x d : Vec n) (t : ℝ) (z : Vec n) :=
    H t (x - z) d (e i) • A i z
  let Q (i : Fin n) (x d : Vec n) (t : ℝ) := ∫ z : Vec n, F i x d t z
  let J (i : Fin n) (x d : Vec n) := ∫ t in Ioc (0 : ℝ) 1, Q i x d t
  have hL' (x d : Vec n) : L x d = ∑ i, J i x d := hL x d
  have hbdd (i : Fin n) : ∃ B : ℝ, ∀ z, ‖A i z‖ ≤ B := ⟨Ba, hBa i⟩
  have hpoint (i : Fin n) (x d : Vec n) :
      IntegrableOn (Q i x d) (Ioc (0 : ℝ) 1) ∧
        (∫ t in Ioc (0 : ℝ) 1, ‖Q i x d t‖) ≤ S d i :=
    integrableOn_and_integral_norm_heatHessian_convolution_unitTime
      n m α hα hα₁ x d (e i) K (A i) (hbdd i) (hA i)
  have hdir (x : Vec n) : ∀ d : Vec n, ‖L x d‖ ≤ C₀ * ‖d‖ := by
    apply linearMap_bound_of_unit_directions (L x)
    intro d hd
    rw [hL']
    calc
      ‖∑ i, J i x d‖ ≤ ∑ i, ‖J i x d‖ := norm_sum_le _ _
      _ ≤ ∑ i, S d i := Finset.sum_le_sum fun i _ =>
        (norm_integral_le_integral_norm (Q i x d)).trans (hpoint i x d).2
      _ ≤ C₀ := hC₀.2 d hd.le
  let G (x : Vec n) := (L x).mkContinuous C₀ (hdir x)
  refine ⟨G, fun x d => hL x d, fun x => (G x).opNorm_le_bound hC₀.1 (hdir x), ?_⟩
  have hspace (i : Fin n) (x d : Vec n) {t : ℝ} (ht : 0 < t) :
      Integrable (F i x d t) := by
    have hk : Integrable (fun z : Vec n => H t (x - z) d (e i)) :=
      (integrable_heatKernel_directional_hessian ht d (e i)).comp_sub_left x
    refine (hk.norm.const_mul (Ba : ℝ)).mono'
      (hk.aestronglyMeasurable.smul ((hA i).continuous hα).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      change ‖H t (x - z) d (e i) • A i z‖ ≤ (Ba : ℝ) * ‖H t (x - z) d (e i)‖
      rw [norm_smul, mul_comm (Ba : ℝ)]
      exact mul_le_mul_of_nonneg_left (hBa i z) (norm_nonneg _)
  have hJsub (i : Fin n) (x y d : Vec n) :
      J i y d - J i x d = ∫ t in Ioc (0 : ℝ) 1, ∫ z : Vec n,
        (H t (y - z) d (e i) - H t (x - z) d (e i)) • A i z := by
    change (∫ t in Ioc (0 : ℝ) 1, Q i y d t) - (∫ t in Ioc (0 : ℝ) 1, Q i x d t) = _
    rw [← integral_sub (hpoint i y d).1 (hpoint i x d).1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1)
      measurableSet_Ioc] with t ht
    change (∫ z : Vec n, F i y d t z) - (∫ z : Vec n, F i x d t z) = _
    rw [← integral_sub (hspace i y d ht.1) (hspace i x d ht.1)]
    simp only [F, sub_smul]
  intro x y hxy hxy₁
  let u : Vec n := ‖x - y‖⁻¹ • (y - x)
  let r : ℝ := ‖x - y‖ ^ (α : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have hunit (d : Vec n) (hd : ‖d‖ = 1) (i : Fin n) :
      ‖J i y d - J i x d‖ ≤ I u d i * r := by
    rw [hJsub]
    have h := (hD (Vec m) K (A i) (hbdd i) (hA i) x y d (e i) hxy hxy₁).2
    simpa only [H, I, U, u, r, a, hd, inv_one, one_smul, mul_one, one_mul] using h
  have hdiff (d : Vec n) (hd : ‖d‖ = 1) :
      ‖(L y - L x) d‖ ≤ C₁ x y * r := by
    rw [LinearMap.sub_apply, hL', hL', ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖J i y d - J i x d‖ := norm_sum_le _ _
      _ ≤ ∑ i, I u d i * r := Finset.sum_le_sum fun i _ => hunit d hd i
      _ = (∑ i, I u d i) * r := (Finset.sum_mul ..).symm
      _ ≤ C₁ x y * r := mul_le_mul_of_nonneg_right ((hC₁ x y).2 d hd.le) hr
  have hbound := mul_nonneg (hC₁ x y).1 hr
  rw [norm_sub_rev (G x) (G y)]
  apply (G y - G x).opNorm_le_bound hbound
  intro d
  change ‖(L y - L x) d‖ ≤ (C₁ x y * r) * ‖d‖
  exact linearMap_bound_of_unit_directions (L y - L x) hdiff d

end Schauder
