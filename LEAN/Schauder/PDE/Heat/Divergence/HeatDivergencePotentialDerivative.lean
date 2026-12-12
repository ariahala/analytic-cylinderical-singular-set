import Schauder.PDE.Heat.Divergence.HeatDivergenceUnitTimeContinuousGradient
import Schauder.PDE.Heat.Divergence.HeatDivergencePotentialSegment
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint
import Schauder.PDE.Heat.Convolution.HeatPotentialSegmentDerivative
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators NNReal

/-- Rewrite a unit-time integral using the square-time parameter of the heat reconstruction. -/
theorem squareTime_integral_substitution {m : ℕ} (g : ℝ → Vec m) :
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

private theorem squareTime_hessian_eval {n : ℕ} (t : ℝ) (z w b : Vec n) :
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

-- An integrable majorant is needed only for profiles with a nonzero Bochner
-- integral. Their directions lie in a subspace with a finite basis.
private theorem directional_profile_integral_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] (Vec n → ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ d : E, ‖d‖ ≤ R → (∫ z : Vec n, ‖T d z‖) ≤ B := by
  classical
  let P : Submodule ℝ E :=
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
      ∀ᵐ z ∂(volume : Measure (Vec n)), ‖T (b j : E) z‖ ≤ f z := (b j).property
  choose f hfi hf using hb
  let c (j : ι) : P →L[ℝ] ℝ :=
    ⟨b.coord j, (b.coord j).continuous_of_finiteDimensional⟩
  let M (j : ι) : ℝ := ‖c j‖ * R
  have hM (j : ι) : 0 ≤ M j := mul_nonneg (c j).opNorm_nonneg hR
  let B : ℝ := ∑ j : ι, M j * (∫ z, f j z)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hM j) (integral_nonneg_of_ae ((hf j).mono fun _ hz =>
      (norm_nonneg _).trans hz))
  refine ⟨B, fun d hd => ?_⟩
  by_cases hi : Integrable (fun z => ‖T d z‖)
  · let p : P := ⟨d, fun z => ‖T d z‖, hi, ae_of_all _ fun _ => le_rfl⟩
    have hcoeff (j : ι) : ‖b.repr p j‖ ≤ M j := by
      calc
        ‖b.repr p j‖ = ‖c j p‖ := rfl
        _ ≤ ‖c j‖ * ‖p‖ := (c j).le_opNorm p
        _ ≤ ‖c j‖ * R := mul_le_mul_of_nonneg_left hd (c j).opNorm_nonneg
        _ = M j := rfl
    have hrepr (z : Vec n) : T d z = ∑ j : ι, b.repr p j * T (b j : E) z := by
      have he := congrArg (fun q : P => T (q : E) z) (b.sum_repr p)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he.symm
    have hall : ∀ᵐ z ∂(volume : Measure (Vec n)), ∀ j : ι,
        ‖T (b j : E) z‖ ≤ f j z := ae_all_iff.2 hf
    have hle : ∀ᵐ z ∂(volume : Measure (Vec n)),
        ‖T d z‖ ≤ ∑ j : ι, M j * f j z := by
      filter_upwards [hall] with z hz
      rw [hrepr z]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hz j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hcoeff j) ((norm_nonneg _).trans (hz j)))
    have hmajor (j : ι) : Integrable (fun z => M j * f j z) := (hfi j).const_mul _
    calc
      _ ≤ ∫ z, ∑ j : ι, M j * f j z :=
        integral_mono_ae hi (integrable_finsetSum _ fun j _ => hmajor j) hle
      _ = B := by
        rw [integral_finsetSum Finset.univ (fun j _ => hmajor j)]
        simp only [B, integral_const_mul]
  · rw [integral_undef hi]
    exact hB

private theorem third_moment_unitBall_bound {n : ℕ} (a : ℝ) (v : Vec n) :
    ∃ B : ℝ, ∀ u d : Vec n, ‖u‖ ≤ 1 → ‖d‖ ≤ 1 →
      (∫ z : Vec n,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) d) v‖ *
          ‖z‖ ^ a) ≤ B := by
  classical
  let ι := Fin (Module.finrank ℝ (Vec n))
  let b : Module.Basis ι ℝ (Vec n) := Module.finBasis ℝ (Vec n)
  let c (j : ι) : Vec n →L[ℝ] ℝ :=
    ⟨b.coord j, (b.coord j).continuous_of_finiteDimensional⟩
  let Q : ℝ := ∑ j : ι, ‖c j‖
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => norm_nonneg (c j)
  have hc (p : Vec n) (hp : ‖p‖ ≤ 1) (j : ι) : ‖b.repr p j‖ ≤ Q := by
    calc
      ‖b.repr p j‖ = ‖c j p‖ := rfl
      _ ≤ ‖c j‖ * ‖p‖ := (c j).le_opNorm p
      _ ≤ ‖c j‖ * 1 := mul_le_mul_of_nonneg_left hp (c j).opNorm_nonneg
      _ = ‖c j‖ := mul_one _
      _ ≤ Q := Finset.single_le_sum (fun k _ => norm_nonneg (c k)) (Finset.mem_univ j)
  let H (z : Vec n) := fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z
  let W (k : ι × ι) (z : Vec n) := ‖z‖ ^ a * ((H z (b k.1)) (b k.2)) v
  let T : ((ι × ι) → ℝ) →ₗ[ℝ] (Vec n → ℝ) :=
    { toFun := fun p z => ∑ k, p k * W k z
      map_add' := by
        intro p q
        funext z
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r p
        funext z
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
          mul_assoc, Finset.mul_sum] }
  obtain ⟨B, hB⟩ := directional_profile_integral_bound T (mul_nonneg hQ hQ)
  refine ⟨B, fun u d hu hd => ?_⟩
  let p (k : ι × ι) := b.repr u k.1 * b.repr d k.2
  have hp : ‖p‖ ≤ Q * Q := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hQ hQ)).2
    intro k
    dsimp only [p]
    rw [norm_mul]
    exact mul_le_mul (hc u hu k.1) (hc d hd k.2) (norm_nonneg _) hQ
  have hprofile (z : Vec n) : T p z = ‖z‖ ^ a * ((H z u) d) v := by
    have hH : ((H z u) d) v = ∑ i : ι, ∑ j : ι,
        b.repr u i * (b.repr d j * ((H z (b i)) (b j)) v) := by
      conv_lhs => rw [← b.sum_repr u, ← b.sum_repr d]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    change (∑ k : ι × ι, p k * W k z) = _
    rw [hH, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [p, W]
    ring
  have heq (z : Vec n) : ‖T p z‖ = ‖((H z u) d) v‖ * ‖z‖ ^ a := by
    rw [hprofile, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      mul_comm]
  simpa only [heq, H] using hB p hp

/-- The square-time divergence potential has the packaged unit-time Hessian
field as its Fréchet derivative, with the same operator-norm bounds. -/
theorem hasFDerivAt_heatDivergence_squareTime_potential
    {n m : ℕ} (hn : 1 ≤ n)
    (α K B : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (F : Fin n → Vec n → Vec m) (hF : ∀ i, HolderWith K α (F i))
    (hB : ∀ i z, ‖F i z‖ ≤ (B : ℝ)) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let P (p : Vec n) :=
      ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z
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
        (∀ x, HasFDerivAt P (G x) x) ∧
        (∀ x, ‖G x‖ ≤ C₀) ∧
        (∀ x y, 0 < ‖x - y‖ → ‖x - y‖ < 1 →
          ‖G x - G y‖ ≤ C₁ x y * ‖x - y‖ ^ (α : ℝ)) := by
  intro e P
  obtain ⟨D, hD⟩ :=
    exists_heatDivergence_unitTime_continuousGradient α K B hα hα₁
      (fun i => e i) F hF hB
  refine ⟨D, ?_⟩
  intro a S U I C₀ C₁
  obtain ⟨G, hG, hG₀, hG₁⟩ := hD
  refine ⟨G, ?_, hG₀, hG₁⟩
  have ha : 0 < a := by exact_mod_cast hα
  have ha₁ : a < 1 := by exact_mod_cast hα₁
  have hmoment (i : Fin n) : ∃ M : ℝ, ∀ u d : Vec n, ‖u‖ ≤ 1 → ‖d‖ ≤ 1 →
      U u d i ≤ M := third_moment_unitBall_bound a (‖e i‖⁻¹ • e i)
  choose M hM using hmoment
  let C : ℝ := ∑ i : Fin n,
    (2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
      2 * ((K : ℝ) * ‖e i‖ * M i) / (1 - a))
  have hC₁ (x y : Vec n) (hxy : 0 < ‖x - y‖) : C₁ x y ≤ C := by
    let u : Vec n := ‖x - y‖⁻¹ • (y - x)
    have hu : ‖u‖ ≤ 1 := by
      calc
        ‖u‖ = 1 := by
          change ‖‖x - y‖⁻¹ • (y - x)‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            norm_sub_rev y x, inv_mul_cancel₀ hxy.ne']
        _ ≤ 1 := le_rfl
    apply csSup_le
    · exact ⟨∑ i : Fin n, I u 0 i, 0, by simp, rfl⟩
    · rintro r ⟨d, hd, rfl⟩
      apply Finset.sum_le_sum
      intro i _
      change 2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
          2 * ((K : ℝ) * ‖e i‖ * U u d i) / (1 - a) ≤
        2 * ((D : ℝ) * (K : ℝ) * ‖e i‖) / a +
          2 * ((K : ℝ) * ‖e i‖ * M i) / (1 - a)
      have hweighted :
          (K : ℝ) * ‖e i‖ * U u d i ≤ (K : ℝ) * ‖e i‖ * M i :=
        mul_le_mul_of_nonneg_left (hM i u d hu hd)
          (mul_nonneg K.coe_nonneg (norm_nonneg (e i)))
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hweighted (show (0 : ℝ) ≤ 2 by norm_num))
        (sub_nonneg.mpr ha₁.le))
  have hcont : Continuous G := by
    apply continuous_iff_continuousAt.2
    intro x
    let g (y : Vec n) := C * ‖x - y‖ ^ a
    have hg : Continuous g := continuous_const.mul
      ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id).norm)
    have hgx : g x = 0 := by
      simp only [g, sub_self, norm_zero, Real.zero_rpow ha.ne', mul_zero]
    apply Metric.continuousAt_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hg.continuousAt ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun y hy => ?_⟩
    by_cases hyx : y = x
    · simpa only [hyx, dist_self] using hε
    have hr : 0 < ‖x - y‖ :=
      norm_pos_iff.2 (sub_ne_zero.mpr fun h => hyx h.symm)
    have hr₁ : ‖x - y‖ < 1 := by
      rw [norm_sub_rev x y, ← dist_eq_norm]
      exact hy.trans_le (min_le_right _ _)
    have hgclose := hclose (lt_of_lt_of_le hy (min_le_left _ _))
    rw [hgx, dist_zero_right] at hgclose
    rw [dist_eq_norm, norm_sub_rev]
    calc
      ‖G x - G y‖ ≤ C₁ x y * ‖x - y‖ ^ a := hG₁ x y hr hr₁
      _ ≤ g y := mul_le_mul_of_nonneg_right (hC₁ x y hr)
        (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ‖g y‖ := le_abs_self _
      _ < ε := hgclose
  have heval (x w : Vec n) :
      G x w = ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel (s ^ 2)) v (e i))
          (x - z) w • F i z := by
    let J (i : Fin n) (t : ℝ) := ∫ z : Vec n,
      (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) w) (e i) • F i z
    have hJ (i : Fin n) : IntegrableOn (J i) (Ioc (0 : ℝ) 1) :=
      (integrableOn_and_integral_norm_heatHessian_convolution_unitTime
        n m α hα hα₁ x w (e i) K (F i) ⟨B, hB i⟩ (hF i)).1
    calc
      G x w = ∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1, J i t := hG x w
      _ = ∫ t in Ioc (0 : ℝ) 1, ∑ i : Fin n, J i t :=
        (integral_finsetSum Finset.univ (fun i _ => hJ i)).symm
      _ = ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, J i (s ^ 2) :=
        squareTime_integral_substitution _
      _ = _ := by simp only [J, squareTime_hessian_eval]
  intro x
  refine hasFDerivAt_of_unitSegment_integral_eq_sub n m univ isOpen_univ P G
    hcont.continuousOn ?_ (mem_univ x)
  intro p _ q _
  have hdir : p + (q - p) = q := by abel
  have hseg :=
    heatDivergence_squareTime_potential_sub_eq_gradient_segment hn
      α K B hα hα₁ F hF hB p (q - p)
  change P (p + (q - p)) - P p =
    ∫ r in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, (2 * s) •
      ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (fun v : Vec n => fderiv ℝ (heatKernel (s ^ 2)) v (e i))
          (p + r • (q - p) - z) (q - p) • F i z at hseg
  rw [hdir] at hseg
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  simpa only [heval] using hseg

end Schauder
