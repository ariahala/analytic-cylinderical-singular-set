import Schauder.Geometry.Sphere.Sobolev.HmRoughEnergyPairing

/-! First-order spectral coefficient bounds for the smooth tangent Sobolev core. -/

namespace Schauder

open MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

variable {A : LinkAtlas 2 hmSphere}

/-- Scalar multiplication of a smooth tangent field by a real constant. -/
private def smulSmoothHmTangentSection (c : ℝ) (u : SmoothHmTangentSection A) :
    SmoothHmTangentSection A :=
  ⟨fun θ => c • u.val θ,
    fun θ => by simp only [real_inner_smul_left, u.property.1, mul_zero],
    fun i m => (u.property.2 i m).const_smul c⟩

private theorem smoothHmTangentSectionJet_smul (c : ℝ) (u : SmoothHmTangentSection A) (s : ℕ) :
    (smoothHmTangentSectionJet A s (smulSmoothHmTangentSection c u)).val =
      c • (smoothHmTangentSectionJet A s u).val := by
  ext t : 1
  apply Lp.ext
  let v := smulSmoothHmTangentSection c u
  let U := (smoothHmTangentSectionJet A s u).val
  change (∀ᵐ p ∂(volume : Measure (Vec 2)),
    ((smoothHmTangentSectionJet A s v).val t) p = (c • U t) p)
  filter_upwards [ae_smoothHmTangentSobolev A v.val v.property.1 v.property.2 t,
    ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 t, Lp.coeFn_smul c (U t)]
    with p hv hu hsmul
  change (U t) p = hmWeightedJet A u.val t p at hu
  rw [hv, hsmul, Pi.smul_apply, hu]
  simpa only [v, smulSmoothHmTangentSection, zero_smul, add_zero] using
    hmWeightedJet_linear_combination A u.val u.val u.property.2 u.property.2 c 0 t p

/-- The order-one pairing with a smooth eigenmode is the value pairing
multiplied by the eigenvalue of one minus the rough Laplacian. -/
theorem inner_hmOrderOne_smoothEigenmode (u e : SmoothHmTangentSection A) (ν : ℝ)
    (he : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      ν • e.val (A.param i p) = e.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) e.val 2 (fun _ => a) p) :
    ⟪(smoothHmTangentSectionJet A 1 e).val, (smoothHmTangentSectionJet A 1 u).val⟫_ℝ =
      ν * ⟪(smoothHmTangentSectionJet A 0 e).val, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ := by
  rw [real_inner_comm (smoothHmTangentSectionJet A 1 u).val
      (smoothHmTangentSectionJet A 1 e).val,
    inner_smoothHmTangentSectionJet_one_eq_rough_pairing A u e
      (smulSmoothHmTangentSection ν e) he,
    smoothHmTangentSectionJet_smul, real_inner_smul_right,
    real_inner_comm (smoothHmTangentSectionJet A 0 e).val
      (smoothHmTangentSectionJet A 0 u).val]

/-- Applying one minus the rough Laplacian multiplies a smooth section's
value coefficient against an eigenmode by the shifted eigenvalue. -/
theorem inner_hmSmoothValue_rough_image_smoothEigenmode
    (u v e : SmoothHmTangentSection A) (ν : ℝ)
    (hu : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      v.val (A.param i p) = u.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) u.val 2 (fun _ => a) p)
    (he : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      ν • e.val (A.param i p) = e.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) e.val 2 (fun _ => a) p) :
    ⟪(smoothHmTangentSectionJet A 0 e).val, (smoothHmTangentSectionJet A 0 v).val⟫_ℝ =
      ν * ⟪(smoothHmTangentSectionJet A 0 e).val, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ := by
  rw [← inner_smoothHmTangentSectionJet_one_eq_rough_pairing A e u v hu]
  exact inner_hmOrderOne_smoothEigenmode u e ν he

private theorem inner_hmOrderOne_sqrt_inv_smul_eigenmode (u e : SmoothHmTangentSection A)
    {ν : ℝ} (hν : 0 < ν)
    (he : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      ν • e.val (A.param i p) = e.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) e.val 2 (fun _ => a) p) :
    ⟪(Real.sqrt ν)⁻¹ • (smoothHmTangentSectionJet A 1 e).val,
        (smoothHmTangentSectionJet A 1 u).val⟫_ℝ =
      Real.sqrt ν * ⟪(smoothHmTangentSectionJet A 0 e).val, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ := by
  have hp := ne_of_gt (Real.sqrt_pos.2 hν)
  have hs : (Real.sqrt ν)⁻¹ * ν = Real.sqrt ν := by
    calc
      _ = (Real.sqrt ν)⁻¹ * (Real.sqrt ν) ^ 2 := by rw [Real.sq_sqrt hν.le]
      _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [real_inner_smul_left, inner_hmOrderOne_smoothEigenmode u e ν he, ← mul_assoc, hs]

variable {I : Type*} (ν : I → ℝ) (hν : ∀ i, 0 < ν i) (e : I → SmoothHmTangentSection A)
  (he : ∀ (k : I) (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
    ν k • (e k).val (A.param i p) = (e k).val (A.param i p) -
      ∑ a : Fin 3, hmTangentFrameJet (A.param i) (e k).val 2 (fun _ => a) p)
  (b : I → LinkJetL2 A 0) (hb : Orthonormal ℝ b)
  (hrep : ∀ i, (smoothHmTangentSectionJet A 0 (e i)).val = b i)

include hν he hb hrep in
private theorem orthonormal_hmOrderOne_sqrt_inv_smul_eigenmodes :
    Orthonormal ℝ (fun i => (Real.sqrt (ν i))⁻¹ • (smoothHmTangentSectionJet A 1 (e i)).val) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [real_inner_smul_right, inner_hmOrderOne_sqrt_inv_smul_eigenmode
    (e j) (e i) (hν i) (he i), hrep, hrep, (orthonormal_iff_ite.mp hb)]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hν i)))]
  · rw [ite_eq_right hij, mul_zero, mul_zero]

include hν he hb hrep in
/-- First-order Bessel's inequality on the smooth tangent core. -/
theorem sum_hmShifted_value_coeff_sq_le_orderOne_normSq
    (u : SmoothHmTangentSection A) (F : Finset I) :
    (∑ i ∈ F, ν i * ⟪b i, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ ^ 2) ≤
      ‖(smoothHmTangentSectionJet A 1 u).val‖ ^ 2 := by
  have h := (orthonormal_hmOrderOne_sqrt_inv_smul_eigenmodes ν hν e he b hb hrep)
    |>.sum_inner_products_le (s := F) (smoothHmTangentSectionJet A 1 u).val
  calc
    _ = ∑ i ∈ F, ‖⟪(Real.sqrt (ν i))⁻¹ • (smoothHmTangentSectionJet A 1 (e i)).val,
          (smoothHmTangentSectionJet A 1 u).val⟫_ℝ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_hmOrderOne_sqrt_inv_smul_eigenmode u (e i) (hν i) (he i), hrep i,
        Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hν i).le]
    _ ≤ _ := h

include hν he hb hrep in
/-- A finite linear combination of smooth orthonormal value eigenmodes has
exact first-order squared norm given by the shifted spectral weights. -/
theorem hm_orderOne_finset_eigenmode_normSq (F : Finset I) (c : I → ℝ) :
    ‖∑ i ∈ F, c i • (smoothHmTangentSectionJet A 1 (e i)).val‖ ^ 2 =
      ∑ i ∈ F, ν i * (c i) ^ 2 := by
  let e' (i : I) := (Real.sqrt (ν i))⁻¹ • (smoothHmTangentSectionJet A 1 (e i)).val
  let c' (i : I) := Real.sqrt (ν i) * c i
  have ho : Orthonormal ℝ e' :=
    orthonormal_hmOrderOne_sqrt_inv_smul_eigenmodes ν hν e he b hb hrep
  have heq : (∑ i ∈ F, c i • (smoothHmTangentSectionJet A 1 (e i)).val) =
      ∑ i ∈ F, c' i • e' i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (Real.sqrt (ν i) * c i) •
      ((Real.sqrt (ν i))⁻¹ • (smoothHmTangentSectionJet A 1 (e i)).val)
    rw [smul_smul, mul_comm (Real.sqrt (ν i)), mul_assoc,
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hν i))), mul_one]
  rw [heq, ← real_inner_self_eq_norm_sq, ho.inner_sum c' c' F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_to_real, ← pow_two]
  change (Real.sqrt (ν i) * c i) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (hν i).le]

end

end Schauder
