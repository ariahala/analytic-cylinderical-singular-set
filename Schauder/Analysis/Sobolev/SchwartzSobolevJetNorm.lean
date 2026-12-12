import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-! The Hilbert Sobolev norm of Schwartz functions and their directional jets. -/

namespace Schauder

open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv Real RealInnerProductSpace ENNReal

noncomputable section

variable {n : ℕ} {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def sobolevFourierWeight (s : ℝ) (u : 𝓢(E n, F)) (ξ : E n) : F :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ

omit [CompleteSpace F] in
private theorem integrable_sq_sobolevFourierWeight (s : ℝ) (u : 𝓢(E n, F)) :
    Integrable (fun ξ => ‖sobolevFourierWeight s u ξ‖ ^ 2) :=
  (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2).integrable_norm_pow two_ne_zero

private theorem norm_sq_eq_integral_sobolevFourierWeight (s : ℝ) (u : 𝓢(E n, F)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ∫ ξ, ‖sobolevFourierWeight s u ξ‖ ^ 2 := by
  have hw := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, hw.eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num [sobolevFourierWeight]

omit [CompleteSpace F] in
private theorem norm_sq_sobolevFourierWeight (s : ℝ) (u : 𝓢(E n, F)) (ξ : E n) :
    ‖sobolevFourierWeight s u ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := by
  rw [sobolevFourierWeight, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  norm_num

/-- The Sobolev norm one order higher is the lower norm plus the
corresponding Sobolev norms of first coordinate derivatives, in squares. -/
theorem schwartz_sobolev_succ_norm_sq (s : ℝ) (u : 𝓢(E n, F)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 +
        (2 * π)⁻¹ ^ 2 * ∑ i : Fin n,
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{EuclideanSpace.single i (1 : ℝ)} u)‖ ^ 2 := by
  simp_rw [norm_sq_eq_integral_sobolevFourierWeight]
  rw [← integral_finsetSum _ (fun i _ => integrable_sq_sobolevFourierWeight s _),
    ← integral_const_mul,
    ← integral_add (integrable_sq_sobolevFourierWeight s u)
      ((integrable_finsetSum _ (fun i _ => integrable_sq_sobolevFourierWeight s _)).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp_rw [norm_sq_sobolevFourierWeight]
  have hsum : ∑ i : Fin n, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left ξ
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  simp only [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, Complex.norm_I, Complex.norm_ofNat, Real.abs_pi, mul_one, sq_abs]
  rw [← Finset.mul_sum]
  have heq (i : Fin n) : (2 ^ 2 * π ^ 2 * ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2) * ‖𝓕 u ξ‖ ^ 2 =
      (2 * π) ^ 2 * ‖𝓕 u ξ‖ ^ 2 * ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 := by ring
  simp_rw [heq, ← Finset.mul_sum, hsum]
  field_simp

private def coordinateOrderJetNormSq (j : ℕ) (u : 𝓢(E n, F)) : ℝ :=
  ∑ I : Fin j → Fin n, ‖(∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} u).toLp 2‖ ^ 2

/-- The sum of squared (L^2) norms of ordered coordinate derivatives
through order `k` of a Schwartz function. -/
def schwartzCoordinateJetNormSq (k : ℕ) (u : 𝓢(E n, F)) : ℝ :=
  ∑ j : Fin (k + 1), coordinateOrderJetNormSq j.val u

omit [CompleteSpace F] in
theorem schwartzCoordinateJetNormSq_eq (k : ℕ) (u : 𝓢(E n, F)) :
    schwartzCoordinateJetNormSq k u =
      ∑ j : Fin (k + 1), ∑ I : Fin j.val → Fin n,
        ‖(∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} u).toLp 2‖ ^ 2 :=
  rfl

omit [CompleteSpace F] in
private theorem coordinateOrderJetNormSq_nonneg (k : ℕ) (u : 𝓢(E n, F)) :
    0 ≤ coordinateOrderJetNormSq k u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace F] in
private theorem coordinateOrderJetNormSq_zero (u : 𝓢(E n, F)) :
    coordinateOrderJetNormSq 0 u = ‖u.toLp 2‖ ^ 2 := by
  simp [coordinateOrderJetNormSq]

omit [CompleteSpace F] in
private theorem schwartzCoordinateJetNormSq_zero (u : 𝓢(E n, F)) :
    schwartzCoordinateJetNormSq 0 u = ‖u.toLp 2‖ ^ 2 := by
  simpa [schwartzCoordinateJetNormSq] using coordinateOrderJetNormSq_zero u

omit [CompleteSpace F] in
private theorem schwartzCoordinateJetNormSq_le_succ (k : ℕ) (u : 𝓢(E n, F)) :
    schwartzCoordinateJetNormSq k u ≤ schwartzCoordinateJetNormSq (k + 1) u := by
  have h := Fin.sum_univ_castSucc (fun j : Fin (k + 2) => coordinateOrderJetNormSq j.val u)
  change schwartzCoordinateJetNormSq (k + 1) u =
    schwartzCoordinateJetNormSq k u + coordinateOrderJetNormSq (k + 1) u at h
  rw [h]
  exact le_add_of_nonneg_right (coordinateOrderJetNormSq_nonneg _ _)

set_option maxHeartbeats 1000000 in
omit [CompleteSpace F] in
private theorem schwartzCoordinateJetNormSq_succ (k : ℕ) (u : 𝓢(E n, F)) :
    schwartzCoordinateJetNormSq (k + 1) u =
      ‖u.toLp 2‖ ^ 2 +
        ∑ a : Fin n, schwartzCoordinateJetNormSq k (∂_{EuclideanSpace.single a (1 : ℝ)} u) := by
  let D (a : Fin n) : E n := EuclideanSpace.single a 1
  have hsplit (j : ℕ) : coordinateOrderJetNormSq (j + 1) u =
        ∑ a : Fin n, coordinateOrderJetNormSq j (∂_{D a} u) := by
    let e := Fin.snocEquiv (fun _ : Fin (j + 1) => Fin n)
    unfold coordinateOrderJetNormSq
    let f (w : Fin n × (Fin j → Fin n)) :=
      ‖(∂^{fun b => D (w.2 b)} (∂_{D w.1} u)).toLp 2‖ ^ 2
    calc
      _ = ∑ w, f w := by
        refine Fintype.sum_equiv e.symm _ f fun I => ?_
        have hderiv : ∂^{fun a => D (I a)} u =
            ∂^{fun b => D ((Fin.init I) b)} (∂_{D (I (Fin.last j))} u) :=
          LineDeriv.iteratedLineDerivOp_succ_right _ _
        simp only [f, e, Fin.snocEquiv_symm_apply]
        rw [hderiv]
      _ = _ := Fintype.sum_prod_type f
  have h := Fin.sum_univ_succ (fun j : Fin (k + 2) => coordinateOrderJetNormSq j.val u)
  change schwartzCoordinateJetNormSq (k + 1) u =
    coordinateOrderJetNormSq 0 u + ∑ j : Fin (k + 1), coordinateOrderJetNormSq (j.val + 1) u at h
  rw [h, coordinateOrderJetNormSq_zero]
  simp_rw [hsplit, schwartzCoordinateJetNormSq]
  rw [Finset.sum_comm]

set_option maxHeartbeats 600000 in
/-- On Schwartz charts, the integer Bessel-potential norm and the (L^2)
coordinate jet norm are equivalent, uniformly over sections. -/
theorem exists_schwartz_sobolev_coordinateJetNormSq_comparison (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : 𝓢(E n, F),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 ≤
        C₁ * schwartzCoordinateJetNormSq k u ∧
      schwartzCoordinateJetNormSq k u ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
  let H (j : ℕ) (u : 𝓢(E n, F)) := ‖SchwartzMap.toBesselPotentialSpaceCLM (j : ℝ) 2 u‖ ^ 2
  let J (j : ℕ) (u : 𝓢(E n, F)) := schwartzCoordinateJetNormSq j u
  let D (a : Fin n) (u : 𝓢(E n, F)) := ∂_{EuclideanSpace.single a (1 : ℝ)} u
  let c : ℝ := (2 * π)⁻¹ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hH₀ (u : 𝓢(E n, F)) : H 0 u = ‖u.toLp 2‖ ^ 2 := by
    change ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ ^ 2 = _
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, SchwartzMap.norm_toLp]
  have hHrec (j : ℕ) (u : 𝓢(E n, F)) :
      H (j + 1) u = H j u + c * ∑ a : Fin n, H j (D a u) := by
    have hj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
    exact (congrArg (fun t : ℝ => ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ ^ 2) hj).trans
      (schwartz_sobolev_succ_norm_sq (j : ℝ) u)
  have hJrec (j : ℕ) (u : 𝓢(E n, F)) :
      J (j + 1) u = H 0 u + ∑ a, J j (D a u) := by
    rw [hH₀]
    exact schwartzCoordinateJetNormSq_succ j u
  have hHnonneg (j : ℕ) (u : 𝓢(E n, F)) : 0 ≤ H j u := sq_nonneg _
  have hHmono (j : ℕ) (u : 𝓢(E n, F)) : H 0 u ≤ H j u := by
    have hr : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have h := BesselPotentialSpace.norm_inclusion_apply_le hr
      (SchwartzMap.toBesselPotentialSpaceCLM (j : ℝ) 2 u)
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  change ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : 𝓢(E n, F),
    H k u ≤ C₁ * J k u ∧ J k u ≤ C₂ * H k u
  induction k with
  | zero =>
    refine ⟨1, 1, zero_le_one, zero_le_one, fun u => ?_⟩
    have he : H 0 u = J 0 u := (hH₀ u).trans (schwartzCoordinateJetNormSq_zero u).symm
    rw [he, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := ih
    let K : ℝ := max 1 (C₂ / c)
    have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
    have hKc : C₂ ≤ K * c := (div_le_iff₀ hc).mp (le_max_right _ _)
    refine ⟨C₁ * (1 + c), K, mul_nonneg hC₁ (by positivity), hK, fun u => ⟨?_, ?_⟩⟩
    · have hJtail : (∑ a : Fin n, J j (D a u)) ≤ J (j + 1) u := by
        rw [hJrec]
        exact le_add_of_nonneg_left (hHnonneg 0 u)
      have hJmono : J j u ≤ J (j + 1) u := schwartzCoordinateJetNormSq_le_succ j u
      rw [hHrec]
      calc
        _ ≤ C₁ * J j u + c * ∑ a : Fin n, C₁ * J j (D a u) :=
          add_le_add (h u).1 (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => (h (D a u)).1) hc.le)
        _ = C₁ * J j u + c * (C₁ * ∑ a : Fin n, J j (D a u)) :=
          congrArg (fun r : ℝ => C₁ * J j u + c * r) 
            (Finset.mul_sum Finset.univ (fun a : Fin n => J j (D a u)) C₁).symm
        _ ≤ C₁ * J (j + 1) u + c * (C₁ * J (j + 1) u) :=
          add_le_add (mul_le_mul_of_nonneg_left hJmono hC₁)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJtail hC₁) hc.le)
        _ = _ := by ring
    · rw [hJrec, hHrec]
      calc
        _ ≤ H j u + ∑ a : Fin n, C₂ * H j (D a u) :=
          add_le_add (hHmono j u) (Finset.sum_le_sum fun a _ => (h (D a u)).2)
        _ = H j u + C₂ * ∑ a : Fin n, H j (D a u) :=
          congrArg (fun r : ℝ => H j u + r) 
            (Finset.mul_sum Finset.univ (fun a : Fin n => H j (D a u)) C₂).symm
        _ ≤ K * H j u + (K * c) * ∑ a : Fin n, H j (D a u) :=
          add_le_add (le_mul_of_one_le_left (hHnonneg j u) (le_max_left _ _))
            (mul_le_mul_of_nonneg_right hKc (Finset.sum_nonneg fun a _ => hHnonneg j (D a u)))
        _ = _ := by ring

omit [CompleteSpace F] in
private theorem norm_sq_toLp_two_eq_integral (u : 𝓢(E n, F)) :
    ‖u.toLp 2‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 := by
  rw [SchwartzMap.norm_toLp' (p := 2) two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

omit [CompleteSpace F] in
/-- Coordinate jet energy equals the integral of the pointwise sum of
the squared norms of the ordinary derivatives on the coordinate frame. -/
theorem ofReal_schwartzCoordinateJetNormSq_eq_lintegral (k : ℕ) (u : 𝓢(E n, F)) :
    ENNReal.ofReal (schwartzCoordinateJetNormSq k u) =
      ∫⁻ p, ENNReal.ofReal (∑ j : Fin (k + 1), ∑ I : Fin j.val → Fin n,
        ‖iteratedFDeriv ℝ j.val (⇑u) p
          (fun a => EuclideanSpace.single (I a) (1 : ℝ))‖ ^ 2) := by
  let D (j : Fin (k + 1)) (I : Fin j.val → Fin n) : 𝓢(E n, F) :=
    ∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} u
  let f (j : Fin (k + 1)) (I : Fin j.val → Fin n) (p : E n) : ℝ≥0∞ :=
    ENNReal.ofReal (‖D j I p‖ ^ 2)
  have hf (j : Fin (k + 1)) (I : Fin j.val → Fin n) : Measurable (f j I) :=
    ((D j I).continuous.norm.pow _).measurable.ennreal_ofReal
  have hterm (j : Fin (k + 1)) (I : Fin j.val → Fin n) :
      ENNReal.ofReal (‖(D j I).toLp 2‖ ^ 2) = ∫⁻ p, f j I p := by
    rw [norm_sq_toLp_two_eq_integral]
    exact ofReal_integral_eq_lintegral_ofReal
      (((D j I).memLp 2).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun p => sq_nonneg (‖D j I p‖))
  calc
    _ = ∑ j : Fin (k + 1), ∑ I : Fin j.val → Fin n, ∫⁻ p, f j I p := by
      unfold schwartzCoordinateJetNormSq
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => coordinateOrderJetNormSq_nonneg _ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold coordinateOrderJetNormSq
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun I _ => hterm j I
    _ = ∫⁻ p, ∑ j : Fin (k + 1), ∑ I : Fin j.val → Fin n, f j I p := by
      rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun I _ => hf j I))]
      exact Finset.sum_congr rfl fun j _ =>
        (lintegral_finsetSum _ (fun I _ => hf j I)).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun I _ => ?_
      unfold f D
      rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

end

end Schauder
