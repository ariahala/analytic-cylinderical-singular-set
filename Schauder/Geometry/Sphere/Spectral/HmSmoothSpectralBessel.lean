import Schauder.Geometry.Sphere.Spectral.HmOrderOneSpectralComparison
import Schauder.Geometry.Sphere.Jacobi.HmGlobalAngularEstimate

/-! Bessel bounds through all orders of the round-sphere tangent Sobolev scale. -/

namespace Schauder

open scoped InnerProductSpace

/-- Finite weighted sums of the smooth tangent spectral coefficients are
controlled by the corresponding covariant Sobolev norm, uniformly in the atlas. -/
theorem exists_uniform_hm_weighted_value_coeff_sq_bound (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : LinkAtlas 2 hmSphere) (I : Type*)
      (b : I → LinkJetL2 A 0) (μ : I → ℝ) (U : I → SmoothHmTangentSection A),
      Orthonormal ℝ b → (∀ i, 4 ≤ μ i) →
      (∀ i j p, hmShiftedAngularAt A 1 (U i) j p = (μ i + 2) • (U i).val (A.param j p.val)) →
      (∀ i, (smoothHmTangentSectionJet A 0 (U i)).val = b i) →
      ∀ (F : Finset I) (u : SmoothHmTangentSection A),
        (∑ i ∈ F, (μ i + 2) ^ s * ⟪b i, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ ^ 2) ≤
          (C * ‖smoothHmTangentSectionJet A s u‖) ^ 2 := by
  induction s using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, zero_le_one, fun A _ b _ _ hb _ _ _ F u => ?_⟩
    simp only [pow_zero, one_mul]
    change _ ≤ ‖(smoothHmTangentSectionJet A 0 u).val‖ ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using
      hb.sum_inner_products_le (s := F) (smoothHmTangentSectionJet A 0 u).val
  | one =>
    refine ⟨1, zero_le_one, fun A _ b μ U hb hμ hU hrep F u => ?_⟩
    have hframe (i : _) (j : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param j).source) :
        (μ i + 2) • (U i).val (A.param j p) = (U i).val (A.param j p) -
          ∑ a : Fin 3, hmTangentFrameJet (A.param j) (U i).val 2 (fun _ => a) p := by
      simpa only [A.hmShiftedAngularAt_eq_frame_trace, one_smul] using (hU i j ⟨p, hp⟩).symm
    change _ ≤ (1 * ‖(smoothHmTangentSectionJet A 1 u).val‖) ^ 2
    simpa only [pow_one, one_mul] using
      sum_hmShifted_value_coeff_sq_le_orderOne_normSq (fun i => μ i + 2)
        (fun i => by linarith only [hμ i]) U hframe b hb hrep u F
  | more m hm _ =>
    obtain ⟨C, hC, hCm⟩ := hm
    obtain ⟨_, D, _, hD, hDm⟩ := exists_uniform_hmShiftedAngular_estimates 1 m
    refine ⟨C * D, mul_nonneg hC hD, ?_⟩
    intro A I b μ U hb hμ hU hrep F u
    obtain ⟨v, hv⟩ := A.exists_hmShiftedAngular_smoothSection 1 u
    have hvFrame (j : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param j).source) :
        v.val (A.param j p) = u.val (A.param j p) -
          ∑ a : Fin 3, hmTangentFrameJet (A.param j) u.val 2 (fun _ => a) p := by
      simpa only [A.hmShiftedAngularAt_eq_frame_trace, one_smul] using hv j ⟨p, hp⟩
    have hweight : (∑ i ∈ F, (μ i + 2) ^ (m + 2) * ⟪b i, (smoothHmTangentSectionJet A 0 u).val⟫_ℝ ^ 2) =
        ∑ i ∈ F, (μ i + 2) ^ m * ⟪b i, (smoothHmTangentSectionJet A 0 v).val⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hframe (j : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param j).source) :
          (μ i + 2) • (U i).val (A.param j p) = (U i).val (A.param j p) -
            ∑ a : Fin 3, hmTangentFrameJet (A.param j) (U i).val 2 (fun _ => a) p := by
        simpa only [A.hmShiftedAngularAt_eq_frame_trace, one_smul] using (hU i j ⟨p, hp⟩).symm
      have h := inner_hmSmoothValue_rough_image_smoothEigenmode u v (U i) (μ i + 2) hvFrame hframe
      rw [hrep i] at h
      rw [h, pow_add, mul_pow, mul_assoc]
    have hnorm := (hDm A u v hv).2
    rw [hweight]
    apply (hCm A I b μ U hb hμ hU hrep F v).trans
    rw [mul_assoc]
    exact (sq_le_sq₀ (mul_nonneg hC (norm_nonneg _))
      (mul_nonneg hC (mul_nonneg hD (norm_nonneg _)))).2
        (mul_le_mul_of_nonneg_left hnorm hC)

end Schauder
