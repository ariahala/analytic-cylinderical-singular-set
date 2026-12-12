import Schauder.PDE.Heat.Divergence.HeatDivergencePotentialDerivative
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeHolder

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators NNReal

-- On the subspace of directions admitting an integrable majorant, a finite
-- basis gives a uniform bound. Outside it, the norm integral is zero.
private theorem basisFlux_unitBall_integral_bound {n : ℕ}
    (T : Vec n →ₗ[ℝ] (Vec n → ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Vec n, ‖u‖ ≤ 1 →
      (∫ z : Vec n, ‖T u z‖) ≤ M := by
  classical
  let P : Submodule ℝ (Vec n) :=
    { carrier := {u | ∃ f : Vec n → ℝ, Integrable f ∧
          ∀ᵐ z ∂(volume : Measure (Vec n)), ‖T u z‖ ≤ f z}
      zero_mem' := by
        refine ⟨fun _ => 0, by simp, ae_of_all _ fun z => ?_⟩
        simp only [map_zero, Pi.zero_apply, norm_zero, le_refl]
      add_mem' := by
        rintro u v ⟨f, hf, hfu⟩ ⟨g, hg, hgv⟩
        refine ⟨fun z => f z + g z, hf.add hg, ?_⟩
        filter_upwards [hfu, hgv] with z hz hz'
        change ‖T (u + v) z‖ ≤ f z + g z
        rw [map_add, Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add hz hz')
      smul_mem' := by
        rintro r u ⟨f, hf, hfu⟩
        refine ⟨fun z => ‖r‖ * f z, hf.const_mul _, ?_⟩
        filter_upwards [hfu] with z hz
        change ‖T (r • u) z‖ ≤ ‖r‖ * f z
        rw [map_smul, Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg r) }
  let ι := Fin (Module.finrank ℝ P)
  let b : Module.Basis ι ℝ P := Module.finBasis ℝ P
  have hb (j : ι) : ∃ f : Vec n → ℝ, Integrable f ∧
      ∀ᵐ z ∂(volume : Measure (Vec n)), ‖T (b j : Vec n) z‖ ≤ f z :=
    (b j).property
  choose f hfi hf using hb
  let c (j : ι) : P →L[ℝ] ℝ :=
    ⟨b.coord j, (b.coord j).continuous_of_finiteDimensional⟩
  let M : ℝ := ∑ j : ι, ‖c j‖ * (∫ z, f j z)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg (c j)) (integral_nonneg_of_ae
      ((hf j).mono fun _ hz => (norm_nonneg _).trans hz))
  refine ⟨M, hM, fun u hu => ?_⟩
  by_cases hi : Integrable (fun z => ‖T u z‖)
  · let p : P := ⟨u, fun z => ‖T u z‖, hi, ae_of_all _ fun _ => le_rfl⟩
    have hc (j : ι) : ‖b.repr p j‖ ≤ ‖c j‖ := by
      calc
        ‖b.repr p j‖ = ‖c j p‖ := rfl
        _ ≤ ‖c j‖ * ‖p‖ := (c j).le_opNorm p
        _ ≤ ‖c j‖ * 1 := mul_le_mul_of_nonneg_left hu (c j).opNorm_nonneg
        _ = ‖c j‖ := mul_one _
    have hrepr (z : Vec n) : T u z = ∑ j : ι, b.repr p j * T (b j : Vec n) z := by
      have h := congrArg (fun q : P => T (q : Vec n) z) (b.sum_repr p)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
    have hall : ∀ᵐ z ∂(volume : Measure (Vec n)), ∀ j : ι,
        ‖T (b j : Vec n) z‖ ≤ f j z := ae_all_iff.2 hf
    have hle : ∀ᵐ z ∂(volume : Measure (Vec n)),
        ‖T u z‖ ≤ ∑ j : ι, ‖c j‖ * f j z := by
      filter_upwards [hall] with z hz
      rw [hrepr z]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hc j) ((norm_nonneg _).trans (hz j)))
    have hmajor (j : ι) : Integrable (fun z => ‖c j‖ * f j z) := (hfi j).const_mul _
    calc
      _ ≤ ∫ z, ∑ j : ι, ‖c j‖ * f j z :=
        integral_mono_ae hi (integrable_finsetSum _ fun j _ => hmajor j) hle
      _ = M := by
        rw [integral_finsetSum Finset.univ (fun j _ => hmajor j)]
        simp only [M, integral_const_mul]
  · rw [integral_undef hi]
    exact hM

private theorem basisFlux_thirdMoment_bound {n : ℕ} (a : ℝ) (d b : Vec n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Vec n, ‖u‖ ≤ 1 →
      (∫ z : Vec n,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) d) b‖ *
          ‖z‖ ^ a) ≤ M := by
  let H (z : Vec n) := fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z
  let T : Vec n →ₗ[ℝ] (Vec n → ℝ) :=
    { toFun := fun u z => ‖z‖ ^ a * ((H z u) d) b
      map_add' := by
        intro u v
        funext z
        simp only [Pi.add_apply, map_add, ContinuousLinearMap.add_apply, mul_add]
      map_smul' := by
        intro r u
        funext z
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring }
  obtain ⟨M, hM, hT⟩ := basisFlux_unitBall_integral_bound T
  refine ⟨M, hM, fun u hu => ?_⟩
  have heq (z : Vec n) : ‖T u z‖ = ‖((H z u) d) b‖ * ‖z‖ ^ a := by
    change ‖‖z‖ ^ a * ((H z u) d) b‖ = _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), mul_comm]
  simpa only [heq, H] using hT u hu

private theorem basisFlux_squareTime_substitution {m : ℕ} (g : ℝ → Vec m) :
    (∫ t in Ioc (0 : ℝ) 1, g t) =
      ∫ s in Ioc (0 : ℝ) 1, (2 * s) • g (s ^ 2) := by
  let f (s : ℝ) := s ^ 2
  have himage : f '' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨pow_pos hs.1 2, by simpa only [f, one_pow] using
        (pow_le_pow_left₀ hs.1.le hs.2 2)⟩
    · intro ht
      refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.2 ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht.2
  have hinj : InjOn f (Ioc (0 : ℝ) 1) := by
    intro s hs t ht h
    change s ^ 2 = t ^ 2 at h
    have hz : (s - t) * (s + t) = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos hs.1 ht.1).ne')
  have hderiv : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasDerivWithinAt f (2 * s) (Ioc (0 : ℝ) 1) s := by
    intro s _
    simpa [f] using
      (hasDerivAt_pow 2 s).hasDerivWithinAt (s := Ioc (0 : ℝ) 1)
  calc
    (∫ t in Ioc (0 : ℝ) 1, g t) = ∫ t in f '' Ioc (0 : ℝ) 1, g t := by rw [himage]
    _ = ∫ s in Ioc (0 : ℝ) 1, |2 * s| • g (f s) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj g
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1)
        measurableSet_Ioc] with s hs
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hs.1.le)]

private theorem basisFlux_hessian_eval {n : ℕ} (t : ℝ) (z w b : Vec n) :
    (fderiv ℝ (fderiv ℝ (heatKernel t)) z w) b =
      fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel t) v b) z w := by
  have hsq : ContDiff ℝ 2 (fun v : Vec n => ‖v‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hgauss : ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) := by
    change ContDiff ℝ 2 (fun v : Vec n => Real.exp (-(‖v‖ ^ 2) / 4))
    apply Real.contDiff_exp.comp
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hk : ContDiff ℝ 2 (heatKernel t : Vec n → ℝ) := by
    change ContDiff ℝ 2 (fun v : Vec n =>
      ((Real.sqrt t ^ n) * (∫ y : Vec n, heatGaussian y))⁻¹ *
        heatGaussian ((Real.sqrt t)⁻¹ • v))
    let L : Vec n →L[ℝ] Vec n := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
    exact contDiff_const.mul (hgauss.comp L.contDiff)
  have hd : ContDiff ℝ 1 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    hk.fderiv_right (by norm_num)
  have he := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z
    (hd.differentiable one_ne_zero z).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec n →L[ℝ] ℝ => L w) he).symm

/-- The square-time potential of a bounded Hölder flux has uniform basis
derivative bounds on the three-quarter ball. The constant depends only on
the source dimension and the Hölder exponent. -/
theorem exists_heatDivergence_squareTime_basis_gradient_bounds
    {n : ℕ} (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (K B : ℝ≥0)
      (F : Fin n → Vec n → Vec m) (hF : ∀ i, HolderWith K α (F i))
      (hB : ∀ i z, ‖F i z‖ ≤ (B : ℝ)),
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      let P (p : Vec n) :=
        ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
          fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z
      ∀ (j : Fin n) (x y : Vec n),
        x ∈ Metric.ball (0 : Vec n) (3 / 4) →
        y ∈ Metric.ball (0 : Vec n) (3 / 4) →
        ‖fderiv ℝ P x (e j)‖ ≤ ((C * K : ℝ≥0) : ℝ) ∧
        ‖(fderiv ℝ P x - fderiv ℝ P y) (e j)‖ ≤
          ((C * K : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let a : ℝ := α
  have ha : 0 < a := by exact_mod_cast hα
  have ha₁ : a < 1 := by exact_mod_cast hα₁
  have he (j : Fin n) : ‖e j‖ = 1 := e.orthonormal.norm_eq_one j
  let H (t : ℝ) (z d b : Vec n) := (fderiv ℝ (fderiv ℝ (heatKernel t)) z d) b
  obtain ⟨D, hD⟩ := integrableOn_and_norm_setIntegral_heatHessian_increment_unitTime
    n α hα hα₁
  have hmoment (i j : Fin n) := basisFlux_thirdMoment_bound a (e j) (e i)
  choose M hM₀ hM using hmoment
  let S (i j : Fin n) : ℝ :=
    (∫ z : Vec n, ‖H 1 z (e j) (e i)‖ * ‖z‖ ^ a) * (2 / a)
  let T (i j : Fin n) : ℝ := 2 * (D : ℝ) / a + 2 * M i j / (1 - a)
  have hS₀ (i j : Fin n) : 0 ≤ S i j :=
    mul_nonneg (integral_nonneg fun z =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
      (div_nonneg (by norm_num) ha.le)
  have hT₀ (i j : Fin n) : 0 ≤ T i j :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) D.coe_nonneg) ha.le)
      (div_nonneg (mul_nonneg (by norm_num) (hM₀ i j)) (sub_nonneg.mpr ha₁.le))
  let R (j : Fin n) : ℝ := ∑ i : Fin n, (2 * S i j + T i j)
  have hR (j : Fin n) : 0 ≤ R j := Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (by norm_num) (hS₀ i j)) (hT₀ i j)
  let C : ℝ≥0 := ⟨∑ j : Fin n, R j, Finset.sum_nonneg fun j _ => hR j⟩
  have hRC (j : Fin n) : R j ≤ (C : ℝ) :=
    Finset.single_le_sum (fun k _ => hR k) (Finset.mem_univ j)
  have hSC (j : Fin n) : (∑ i : Fin n, 2 * S i j) ≤ (C : ℝ) :=
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hT₀ i j)).trans (hRC j)
  have hTC (j : Fin n) : (∑ i : Fin n, T i j) ≤ (C : ℝ) :=
    (Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_left (mul_nonneg (by norm_num) (hS₀ i j))).trans (hRC j)
  -- Pin the directions in the two estimates before specializing the target.
  have hsingle (i j : Fin n) := fun (m : ℕ) (x : Vec n) =>
    integrableOn_and_integral_norm_heatHessian_convolution_unitTime
      n m α hα hα₁ x (e j) (e i)
  have hincrement (i j : Fin n) := fun (m : ℕ) (K : ℝ≥0)
      (A : Vec n → Vec m) (hb : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B)
      (hA : HolderWith K α A) (x y : Vec n) =>
    hD (Vec m) K A hb hA x y (e j) (e i)
  refine ⟨C, ?_⟩
  intro m K B F hF hB e' P
  obtain ⟨_, G, hG, _, _⟩ :=
    exists_heatDivergence_unitTime_continuousGradient α K B hα hα₁
      (fun i => e i) F hF hB
  let Q (i : Fin n) (x d : Vec n) (t : ℝ) : Vec m :=
    ∫ z : Vec n, H t (x - z) d (e i) • F i z
  let J (i : Fin n) (x d : Vec n) : Vec m := ∫ t in Ioc (0 : ℝ) 1, Q i x d t
  have hEval (x d : Vec n) : G x d = ∑ i : Fin n, J i x d := hG x d
  have hb (i : Fin n) : ∃ b : ℝ, ∀ z, ‖F i z‖ ≤ b := ⟨B, hB i⟩
  have hpoint (i j : Fin n) (x : Vec n) :
      IntegrableOn (Q i x (e j)) (Ioc (0 : ℝ) 1) ∧
        (∫ t in Ioc (0 : ℝ) 1, ‖Q i x (e j) t‖) ≤ S i j * (K : ℝ) := by
    have hp := hsingle i j m x K (F i) (hb i) (hF i)
    refine ⟨hp.1, hp.2.trans_eq ?_⟩
    dsimp only [S, H, a]
    ring
  have hsize (j : Fin n) (x : Vec n) :
      ‖G x (e j)‖ ≤ (∑ i : Fin n, S i j) * (K : ℝ) := by
    rw [hEval, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_integral_le_integral_norm (Q i x (e j))).trans (hpoint i j x).2
  have hspace (i : Fin n) (x d : Vec n) {t : ℝ} (ht : 0 < t) :
      Integrable (fun z : Vec n => H t (x - z) d (e i) • F i z) := by
    have hk : Integrable (fun z : Vec n => H t (x - z) d (e i)) :=
      (integrable_heatKernel_directional_hessian ht d (e i)).comp_sub_left x
    refine (hk.norm.const_mul (B : ℝ)).mono'
      (hk.aestronglyMeasurable.smul ((hF i).continuous hα).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [norm_smul, mul_comm (B : ℝ)]
      exact mul_le_mul_of_nonneg_left (hB i z) (norm_nonneg _)
  have hsub (i j : Fin n) (x y : Vec n) :
      J i y (e j) - J i x (e j) =
        ∫ t in Ioc (0 : ℝ) 1, ∫ z : Vec n,
          (H t (y - z) (e j) (e i) - H t (x - z) (e j) (e i)) • F i z := by
    change (∫ t in Ioc (0 : ℝ) 1, Q i y (e j) t) -
      (∫ t in Ioc (0 : ℝ) 1, Q i x (e j) t) = _
    rw [← integral_sub (hpoint i j y).1 (hpoint i j x).1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1)
      measurableSet_Ioc] with t ht
    dsimp only [Q]
    rw [← integral_sub (hspace i y (e j) ht.1) (hspace i x (e j) ht.1)]
    simp only [sub_smul]
  have hnear (j : Fin n) (x y : Vec n) (hxy : 0 < ‖x - y‖) (hxy₁ : ‖x - y‖ < 1) :
      ‖G y (e j) - G x (e j)‖ ≤ (C : ℝ) * (K : ℝ) * ‖x - y‖ ^ a := by
    let u : Vec n := ‖x - y‖⁻¹ • (y - x)
    let r : ℝ := ‖x - y‖ ^ a
    have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
    have hu : ‖u‖ ≤ 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        norm_sub_rev y x, inv_mul_cancel₀ hxy.ne']
    let U (i : Fin n) : ℝ := ∫ z : Vec n,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) (e j)) (e i)‖ * ‖z‖ ^ a
    have hcol (i : Fin n) :
        ‖J i y (e j) - J i x (e j)‖ ≤ T i j * (K : ℝ) * r := by
      rw [hsub]
      have h := (hincrement i j m K (F i) (hb i) (hF i) x y hxy hxy₁).2
      have hbound : ‖∫ t in Ioc (0 : ℝ) 1, ∫ z : Vec n,
          (H t (y - z) (e j) (e i) - H t (x - z) (e j) (e i)) • F i z‖ ≤
          (2 * ((D : ℝ) * (K : ℝ)) / a + 2 * ((K : ℝ) * U i) / (1 - a)) * r := by
        simpa only [H, U, u, r, a, he, inv_one, one_smul, mul_one] using h
      refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hr)
      calc
        _ ≤ 2 * ((D : ℝ) * (K : ℝ)) / a +
            2 * ((K : ℝ) * M i j) / (1 - a) :=
          add_le_add (le_refl _) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM i j u hu) K.coe_nonneg) (by norm_num))
            (sub_nonneg.mpr ha₁.le))
        _ = T i j * (K : ℝ) := by dsimp only [T]; ring
    rw [hEval y, hEval x, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin n, ‖J i y (e j) - J i x (e j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, T i j * (K : ℝ) * r := Finset.sum_le_sum fun i _ => hcol i
      _ = (∑ i : Fin n, T i j) * (K : ℝ) * r := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ (C : ℝ) * (K : ℝ) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hTC j) K.coe_nonneg) hr
  have hwide (j : Fin n) (x y : Vec n) (hxy : 1 ≤ ‖x - y‖) :
      ‖G x (e j) - G y (e j)‖ ≤ (C : ℝ) * (K : ℝ) * ‖x - y‖ ^ a := by
    have hp : 1 ≤ ‖x - y‖ ^ a := by
      rw [← Real.one_rpow a]
      exact Real.rpow_le_rpow zero_le_one hxy ha.le
    calc
      _ ≤ ‖G x (e j)‖ + ‖G y (e j)‖ := norm_sub_le _ _
      _ ≤ (∑ i : Fin n, 2 * S i j) * (K : ℝ) := by
        rw [← Finset.mul_sum, mul_assoc]
        linarith only [hsize j x, hsize j y]
      _ ≤ (C : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right (hSC j) K.coe_nonneg
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg C.coe_nonneg K.coe_nonneg) hp
  have hinc (j : Fin n) (x y : Vec n) :
      ‖G x (e j) - G y (e j)‖ ≤ (C : ℝ) * (K : ℝ) * ‖x - y‖ ^ a := by
    by_cases h : x = y
    · subst y
      rw [sub_self, sub_self, norm_zero, norm_zero, Real.zero_rpow ha.ne', mul_zero]
    by_cases hlt : ‖x - y‖ < 1
    · rw [norm_sub_rev (G x (e j)) (G y (e j))]
      exact hnear j x y (norm_pos_iff.2 (sub_ne_zero.mpr h)) hlt
    · exact hwide j x y (le_of_not_gt hlt)
  have hcolCont (j : Fin n) : Continuous (fun x => G x (e j)) := by
    apply continuous_iff_continuousAt.2
    intro x
    let g (y : Vec n) := (C : ℝ) * (K : ℝ) * ‖y - x‖ ^ a
    have hg : Continuous g := continuous_const.mul
      ((Real.continuous_rpow_const ha.le).comp (continuous_id.sub continuous_const).norm)
    have hgx : g x = 0 := by
      simp only [g, sub_self, norm_zero, Real.zero_rpow ha.ne', mul_zero]
    apply Metric.continuousAt_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hg.continuousAt ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hgy := hclose hy
    rw [hgx, dist_zero_right] at hgy
    rw [dist_eq_norm]
    exact (hinc j y x).trans_lt ((le_abs_self (g y)).trans_lt hgy)
  -- Compare the ordinary unit-time evaluation with the square-time segment identity.
  have hsquare (x d : Vec n) :
      G x d = ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel (s ^ 2)) v (e i))
          (x - z) d • F i z := by
    have hi (i : Fin n) : IntegrableOn (Q i x d) (Ioc (0 : ℝ) 1) :=
      (integrableOn_and_integral_norm_heatHessian_convolution_unitTime
        n m α hα hα₁ x d (e i) K (F i) (hb i) (hF i)).1
    calc
      G x d = ∑ i : Fin n, J i x d := hEval x d
      _ = ∫ t in Ioc (0 : ℝ) 1, ∑ i : Fin n, Q i x d t :=
        (integral_finsetSum Finset.univ (fun i _ => hi i)).symm
      _ = ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, Q i x d (s ^ 2) :=
        basisFlux_squareTime_substitution _
      _ = _ := by simp only [Q, H, basisFlux_hessian_eval]
  obtain ⟨_, W, hW, _, _⟩ :=
    hasFDerivAt_heatDivergence_squareTime_potential hn α K B hα hα₁ F hF hB
  -- Compare derivatives only on the affine line in the chosen basis direction.
  have hcompare (j : Fin n) (x : Vec n) : G x (e j) = W x (e j) := by
    let ℓ : Vec n →L[ℝ] ℝ :=
      ⟨e.toBasis.coord j, (e.toBasis.coord j).continuous_of_finiteDimensional⟩
    have hℓ : ℓ (e j) = 1 := by
      change e.toBasis.coord j (e.toBasis j) = 1
      simp
    let L : Vec n →L[ℝ] Vec n := ℓ.smulRight (e j)
    let f (z : Vec n) : Vec n := x + L z
    let V (z : Vec n) : Vec n →L[ℝ] Vec m := ℓ.smulRight (G (f z) (e j))
    have hfcont : Continuous f := continuous_const.add L.continuous
    have hVcont : Continuous V :=
      ((ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec m) ℓ).continuous).comp
        ((hcolCont j).comp hfcont)
    have haff (p w : Vec n) (r : ℝ) : f (p + r • w) = f p + r • L w := by
      simp only [f, map_add, map_smul, add_assoc]
    have hline : HasFDerivAt (fun z => P (f z)) (V 0) 0 := by
      refine hasFDerivAt_of_unitSegment_integral_eq_sub n m univ isOpen_univ
        (fun z => P (f z)) V hVcont.continuousOn ?_ (mem_univ (0 : Vec n))
      intro p _ q _
      have hend : f p + L (q - p) = f q := by
        simp only [f, map_sub]
        abel
      have hseg := heatDivergence_squareTime_potential_sub_eq_gradient_segment hn
        α K B hα hα₁ F hF hB (f p) (L (q - p))
      change P (f p + L (q - p)) - P (f p) =
        ∫ r in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, (2 * s) •
          ∑ i : Fin n, ∫ z : Vec n,
            fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel (s ^ 2)) v (e i))
              (f p + r • L (q - p) - z) (L (q - p)) • F i z at hseg
      rw [hend] at hseg
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      change P (f q) - P (f p) =
        ∫ r in Ioc (0 : ℝ) 1, V (p + r • (q - p)) (q - p)
      refine hseg.trans (integral_congr_ae (ae_of_all _ fun r => ?_))
      change (∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel (s ^ 2)) v (e i))
          (f p + r • L (q - p) - z) (L (q - p)) • F i z) =
        V (p + r • (q - p)) (q - p)
      rw [← hsquare (f p + r • L (q - p)) (L (q - p)), ← haff p (q - p) r]
      change G (f (p + r • (q - p))) (ℓ (q - p) • e j) =
        ℓ (q - p) • G (f (p + r • (q - p))) (e j)
      exact map_smul (G (f (p + r • (q - p)))) _ _
    have hf : HasFDerivAt f L (0 : Vec n) := L.hasFDerivAt.const_add x
    have hlineW : HasFDerivAt (fun z => P (f z)) ((W (f 0)).comp L) 0 :=
      (hW (f 0)).comp 0 hf
    have hmaps : V 0 = (W (f 0)).comp L :=
      hline.fderiv.symm.trans hlineW.fderiv
    have hcol := congrArg (fun A : Vec n →L[ℝ] Vec m => A (e j)) hmaps
    simpa only [V, f, map_zero, zero_smul, add_zero, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, L, hℓ, one_smul] using hcol
  intro j x y _ _
  change ‖fderiv ℝ P x (e j)‖ ≤ ((C * K : ℝ≥0) : ℝ) ∧
    ‖(fderiv ℝ P x - fderiv ℝ P y) (e j)‖ ≤
      ((C * K : ℝ≥0) : ℝ) * ‖x - y‖ ^ a
  rw [(hW x).fderiv, (hW y).fderiv, NNReal.coe_mul,
    ContinuousLinearMap.sub_apply, ← hcompare j x, ← hcompare j y]
  refine ⟨(hsize j x).trans (mul_le_mul_of_nonneg_right ?_ K.coe_nonneg), hinc j x y⟩
  refine (Finset.sum_le_sum fun i _ => ?_).trans (hSC j)
  linarith only [hS₀ i j]

end Schauder
