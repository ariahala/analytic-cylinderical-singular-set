import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Uniform kernels for the order-zero dyadic multipliers in Proposition 4.4. -/

namespace Schauder

open MeasureTheory Metric Module
open scoped FourierTransform SchwartzMap LineDeriv RealInnerProductSpace ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem norm_inverse_fourier_le_of_derivative_integrals
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (σ : 𝓢(V, G)) (N : ℕ) {R A : ℝ} (hR : 0 < R)
    (h0 : (∫ ξ, ‖σ ξ‖) ≤ A)
    (hN : ∀ m : V, ‖m‖ ≤ 1 → (∫ ξ, ‖((∂_{m})^[N] σ) ξ‖) ≤ A / R ^ N)
    (x : V) :
    ‖𝓕⁻ σ x‖ ≤ (2 * A) / (1 + (2 * Real.pi * R * ‖x‖) ^ N) := by
  have hbase (f : 𝓢(V, G)) : ‖𝓕⁻ f x‖ ≤ ∫ ξ, ‖f ξ‖ := by
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourier_coe]
    exact Real.norm_fourier_le_integral_norm f (-x)
  let m : V := ‖x‖⁻¹ • x
  have hn : ‖m‖ ≤ 1 := by
    by_cases hx : ‖x‖ = 0
    · simp [m, hx]
    · change ‖‖x‖⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hx]
  have hm : inner ℝ x m = ‖x‖ := by
    by_cases hx : ‖x‖ = 0
    · simp [m, hx]
    · change inner ℝ x (‖x‖⁻¹ • x) = ‖x‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
        ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hd : (2 * Real.pi * ‖x‖) ^ N * ‖𝓕⁻ σ x‖ ≤ A / R ^ N := by
    calc
      _ = ‖𝓕⁻ ((∂_{m})^[N] σ) x‖ := by
        rw [SchwartzMap.fourierInv_iterate_lineDerivOp_apply]
        simp only [norm_smul, norm_pow, norm_mul, norm_neg, Complex.norm_I,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          hm, abs_of_nonneg (norm_nonneg x), mul_one]
      _ ≤ ∫ ξ, ‖((∂_{m})^[N] σ) ξ‖ := hbase _
      _ ≤ _ := hN m hn
  have hd' : (2 * Real.pi * R * ‖x‖) ^ N * ‖𝓕⁻ σ x‖ ≤ A := by
    calc
      _ = R ^ N * ((2 * Real.pi * ‖x‖) ^ N * ‖𝓕⁻ σ x‖) := by
        rw [show 2 * Real.pi * R * ‖x‖ = R * (2 * Real.pi * ‖x‖) by ring, mul_pow]
        ring
      _ ≤ R ^ N * (A / R ^ N) := mul_le_mul_of_nonneg_left hd (pow_nonneg hR.le _)
      _ = A := by field_simp [hR.ne']
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_add, mul_one, mul_comm ‖𝓕⁻ σ x‖]
  linarith only [(hbase σ).trans h0, hd']

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- There is a simultaneous bound for the cutoff derivatives of every order-zero
symbol with the given derivative constants. Its constant precedes the target space
and the symbol. -/
private theorem exists_cutoff_symbol_derivative_bound {N : ℕ} {a : ℝ}
    (ha : 0 < a) (A B : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
        {g : V → G} (_hg : ContDiff ℝ N g),
        (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤
          A i * (1 + ‖x‖ ^ 2) ^ (-(i : ℝ) / 2)) →
        ∀ {R : ℝ} (_hR : 0 < R) {χ : V → ℝ} (_hχ : ContDiff ℝ N χ),
        (∀ x ∈ tsupport χ, a * R ^ 2 ≤ 1 + ‖x‖ ^ 2) →
        (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i / R ^ i) →
        ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (fun z => χ z • g z) x‖ ≤ C / R ^ k := by
  let S (k : ℕ) := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * B i * (A (k - i) * a ^ (-(↑(k - i) : ℝ) / 2))
  have hS (k : ℕ) : 0 ≤ S k := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i))
      (mul_nonneg (hA _) (Real.rpow_nonneg ha.le _))
  refine ⟨∑ k ∈ Finset.range (N + 1), S k, Finset.sum_nonneg fun k _ => hS k, ?_⟩
  intro G _ _ g hg hgA R hR χ hχ hsupp hχB k hk x
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        ((k.choose i : ℝ) * B i * (A (k - i) * a ^ (-(↑(k - i) : ℝ) / 2))) / R ^ k := by
    have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiN := (Nat.sub_le k i).trans hk
    by_cases hx : x ∈ tsupport χ
    · have hscale :
          (1 + ‖x‖ ^ 2) ^ (-(↑(k - i) : ℝ) / 2) ≤
            a ^ (-(↑(k - i) : ℝ) / 2) / R ^ (k - i) := by
        calc
          _ ≤ (a * R ^ 2) ^ (-(↑(k - i) : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos ha (pow_pos hR 2)) (hsupp x hx)
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
          _ = _ := by
            rw [Real.mul_rpow ha.le (pow_nonneg hR.le _), ← Real.rpow_natCast_mul hR.le,
              show (↑(2 : ℕ) : ℝ) * (-(↑(k - i) : ℝ) / 2) = -(↑(k - i) : ℝ) by ring,
              Real.rpow_neg hR.le, Real.rpow_natCast]
            exact (div_eq_mul_inv _ _).symm
      have hg' := (hgA (k - i) hiN x).trans (mul_le_mul_of_nonneg_left hscale (hA _))
      calc
        _ ≤ (k.choose i : ℝ) * (B i / R ^ i) *
            (A (k - i) * (a ^ (-(↑(k - i) : ℝ) / 2) / R ^ (k - i))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hχB i (hik.trans hk) x)
            (Nat.cast_nonneg _)) hg' (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hB i) (pow_nonneg hR.le _)))
        _ = _ := by
          rw [← pow_sub_mul_pow R hik]
          field_simp
    · rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (tsupport_iteratedFDeriv_subset _ h)), norm_zero, mul_zero, zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i))
        (mul_nonneg (hA _) (Real.rpow_nonneg ha.le _))) (pow_nonneg hR.le _)
  refine (norm_iteratedFDeriv_smul_le hχ hg x (by exact_mod_cast hk)).trans
    ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
  exact Finset.single_le_sum (fun k _ => hS k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A positive envelope for dyadic kernels, scaled to have constant mass. -/
def fourierKernelEnvelope (R : ℝ) (x : V) : ℝ :=
  R ^ finrank ℝ V * (1 + ‖R • x‖ ^ 2) ^ (-(finrank ℝ V + 1 : ℝ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierKernelEnvelope_nonneg {R : ℝ} (hR : 0 ≤ R) (x : V) :
    0 ≤ fourierKernelEnvelope R x := by
  unfold fourierKernelEnvelope
  positivity

theorem integrable_fourierKernelEnvelope {R : ℝ} (hR : 0 < R) :
    Integrable (fourierKernelEnvelope (V := V) R) volume := by
  unfold fourierKernelEnvelope
  have hr : (finrank ℝ V : ℝ) < 2 * (finrank ℝ V + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ V)]
  have hint : Integrable (fun x : V => (1 + ‖x‖ ^ 2) ^ (-(finrank ℝ V + 1 : ℝ))) volume := by
    have he : -(2 * (finrank ℝ V + 1 : ℝ)) / 2 = -(finrank ℝ V + 1 : ℝ) := by ring
    simpa only [he] using integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hr
  exact (hint.comp_smul (μ := (volume : Measure V)) hR.ne').const_mul _

theorem integral_fourierKernelEnvelope {R : ℝ} (hR : 0 < R) :
    ∫ x : V, fourierKernelEnvelope R x = ∫ x : V, fourierKernelEnvelope 1 x := by
  unfold fourierKernelEnvelope
  let f : V → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-(finrank ℝ V + 1 : ℝ))
  rw [integral_const_mul]
  change R ^ finrank ℝ V * (∫ x, f (R • x)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume f R (hR := hR.le)]
  simp only [smul_eq_mul, one_pow, one_smul, one_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne')]
  rfl

/-- The common kernel envelope for uniformly controlled order-zero symbols.
The bound depends only on the base dimension, cutoff, and derivative bounds.
In particular it applies in the operator norm on every angular truncation. -/
theorem exists_uniform_dyadic_fourier_kernel_bound (φ : ContDiffBump (0 : V))
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    ∃ L : ℕ, (∀ j x, φ.enlargedLittlewoodPaley L j x * φ.inhomogeneousLittlewoodPaley j x =
        φ.inhomogeneousLittlewoodPaley j x) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
          {g : V → G}, ContDiff ℝ ∞ g →
          (∀ i, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤
            A i * (1 + ‖x‖ ^ 2) ^ (-(i : ℝ) / 2)) →
          ∀ j x, ‖𝓕⁻ (fun ξ => φ.enlargedLittlewoodPaley L j ξ • g ξ) x‖ ≤
            C * fourierKernelEnvelope (2 ^ j) x := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  refine ⟨L, φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL, ?_⟩
  choose B hB hcut using fun k : ℕ => φ.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le L k
  obtain ⟨a, b, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley L
  let d := finrank ℝ V
  let n := d + 1
  let N := 2 * n
  obtain ⟨C, hC, hcutoff⟩ := exists_cutoff_symbol_derivative_bound (V := V) (N := N) ha A B hA hB
  let T := √(max b 0) + 1
  have hT : 0 < T := by positivity
  let V₀ := volume.real (ball (0 : V) 1)
  have hV₀ : 0 ≤ V₀ := measureReal_nonneg
  refine ⟨2 * (C * (T ^ d * V₀)) * 2 ^ n, by positivity, ?_⟩
  intro G _ _ g hg hgA j x
  let R : ℝ := 2 ^ j
  have hR : 0 < R := by positivity
  let χ := φ.enlargedLittlewoodPaley L j
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff_enlargedLittlewoodPaley L j
  let σ : 𝓢(V, G) := ((φ.hasCompactSupport_enlargedLittlewoodPaley L j).smul_right
    (f' := g)).toSchwartzMap (hχ.smul hg)
  have hσ : ⇑σ = fun ξ => χ ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hball : tsupport χ ⊆ closedBall 0 (T * R) := by
    intro ξ hξ
    have hbξ := (hab j ξ hξ).2
    have hsq : ‖ξ‖ ^ 2 ≤ max b 0 * R ^ 2 :=
      (by linarith only [hbξ] : ‖ξ‖ ^ 2 ≤ b * R ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R))
    have hnorm : ‖ξ‖ ≤ √(max b 0) * R := by
      rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_sq hR.le,
        ← Real.sqrt_mul (le_max_right _ _)]
      exact Real.sqrt_le_sqrt hsq
    refine mem_closedBall_zero_iff.mpr (hnorm.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le
  have hbnd : ∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ C / R ^ k := by
    rw [hσ]
    exact hcutoff (hg.of_le (by simp)) (fun k _ => hgA k) hR (hχ.of_le (by simp))
      (fun ξ hξ => (hab j ξ hξ).1) (fun k _ => hcut k j)
  have hvol : volume.real (closedBall (0 : V) (T * R)) = (T ^ d * V₀) * R ^ d := by
    rw [Measure.addHaar_real_closedBall _ _ (mul_nonneg hT.le hR.le), mul_pow]
    dsimp [d, V₀]
    ring
  have hsupp : tsupport (σ : V → G) ⊆ tsupport χ := by
    rw [hσ]
    exact tsupport_smul_subset_left χ g
  let D := C * (T ^ d * V₀)
  have hmass (f : 𝓢(V, G)) {M : ℝ} (hf : tsupport (f : V → G) ⊆ closedBall 0 (T * R))
      (hb : ∀ z, ‖f z‖ ≤ M) : (∫ z, ‖f z‖) ≤ M * ((T ^ d * V₀) * R ^ d) := by
    rw [← hvol]
    have he : (∫ z, ‖f z‖) = ∫ z in closedBall (0 : V) (T * R), ‖f z‖ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hf h)), norm_zero]
    rw [he]
    have h := setIntegral_mono_on (s := closedBall (0 : V) (T * R)) (f := fun z : V => ‖f z‖) (g := fun _ => M)
      f.integrable.norm.integrableOn (integrableOn_const (measure_closedBall_lt_top (μ := (volume : Measure V))).ne)
      isClosed_closedBall.measurableSet (fun z _ => hb z)
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  have h0 : (∫ ξ, ‖σ ξ‖) ≤ D * R ^ d := by
    have h := hmass σ (hsupp.trans hball) (fun ξ => by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using hbnd 0 (Nat.zero_le _) ξ)
    exact h.trans_eq (by dsimp [D]; ring)
  have hN : ∀ m : V, ‖m‖ ≤ 1 →
      (∫ ξ, ‖((∂_{m})^[N] σ) ξ‖) ≤ (D * R ^ d) / R ^ N := by
    intro m hm
    let f := ((∂_{m})^[N] σ)
    have hf : tsupport (f : V → G) ⊆ closedBall 0 (T * R) := by
      dsimp only [f]
      rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp]
      exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans (hsupp.trans hball)
    have hm₀ (ξ : V) : ‖f ξ‖ ≤ C / R ^ N := by
      dsimp only [f]
      rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
        SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      calc
        _ ≤ ‖iteratedFDeriv ℝ N σ ξ‖ * ∏ _ : Fin N, ‖m‖ :=
          (iteratedFDeriv ℝ N σ ξ).le_opNorm _
        _ ≤ ‖iteratedFDeriv ℝ N σ ξ‖ * 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hm) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hbnd N le_rfl ξ
    exact (hmass f hf hm₀).trans_eq (by dsimp [D]; ring)
  rw [← hσ, ← SchwartzMap.fourierInv_coe]
  refine (norm_inverse_fourier_le_of_derivative_integrals σ N hR h0 hN x).trans ?_
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  let z := (R * ‖x‖) ^ 2
  have hz : 0 ≤ z := sq_nonneg _
  have hpow : (1 + z) ^ n ≤ 2 ^ n * (1 + z ^ n) := by
    calc
      _ ≤ (2 * max 1 z) ^ n := by
        gcongr
        simpa [two_mul] using add_le_add (le_max_left 1 z) (le_max_right 1 z)
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        rcases le_total z 1 with h | h
        · rw [max_eq_left h, one_pow]
          exact le_add_of_nonneg_right (pow_nonneg hz _)
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left zero_le_one
  have hscale : z ^ n ≤ (2 * Real.pi * R * ‖x‖) ^ N := by
    dsimp [z, N]
    rw [pow_mul]
    gcongr
    exact le_mul_of_one_le_left hR.le h2pi
  have hcompare : (1 + z) ^ n ≤ 2 ^ n * (1 + (2 * Real.pi * R * ‖x‖) ^ N) :=
    hpow.trans (by gcongr)
  have he : fourierKernelEnvelope R x = R ^ d / (1 + z) ^ n := by
    unfold fourierKernelEnvelope
    rw [norm_smul, Real.norm_of_nonneg hR.le, div_eq_mul_inv]
    change R ^ d * (1 + z) ^ (-(d + 1 : ℝ)) = R ^ d * ((1 + z) ^ n)⁻¹
    rw [show (d : ℝ) + 1 = (n : ℝ) by simp [n],
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [he, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  dsimp only [D]
  calc
    _ = (2 * (C * (T ^ d * V₀)) * R ^ d) * ((1 + z) ^ n) := by ring
    _ ≤ (2 * (C * (T ^ d * V₀)) * R ^ d) *
        (2 ^ n * (1 + (2 * Real.pi * R * ‖x‖) ^ N)) :=
      mul_le_mul_of_nonneg_left hcompare (by positivity)
    _ = _ := by ring

end

end Schauder
