import Schauder.Geometry.Sphere.Spectral.HmFiniteSmoothEigenmodes
import Schauder.Geometry.Sphere.Spectral.HmOrderOneSpectralComparison
import Schauder.Geometry.Sphere.Jacobi.HmGlobalAngularEstimate

/-! The sphere's geometric Sobolev norms of finite spectral sums are
controlled by their coefficients uniformly over sphere atlases. -/

namespace Schauder

open scoped BigOperators InnerProductSpace

open private Schauder.sum_hmTangentFrameJet_two
  from Schauder.Geometry.Sphere.Jacobi.HmSmoothAngularTrace

variable {I : Type*}

private theorem norm_smoothHmTangentSectionJet_zero_finset_eigenmodes
    (A : LinkAtlas 2 hmSphere) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothHmTangentSection A) {b : I → LinkJetL2 A 0} (hb : Orthonormal ℝ b)
    (hrep : ∀ i, (smoothHmTangentSectionJet A 0 (U i)).val = b i) :
    ‖smoothHmTangentSectionJet A 0 (finsetSmoothHmTangentSection A F c U)‖ =
      Real.sqrt (∑ i ∈ F, (c i) ^ 2) := by
  have hsq : ‖smoothHmTangentSectionJet A 0 (finsetSmoothHmTangentSection A F c U)‖ ^ 2 =
      ∑ i ∈ F, (c i) ^ 2 := by
    change ‖(smoothHmTangentSectionJet A 0 (finsetSmoothHmTangentSection A F c U)).val‖ ^ 2 = _
    rw [smoothHmTangentSectionJet_finset_val A 0 F c U]
    simp only [hrep]
    rw [← real_inner_self_eq_norm_sq, hb.inner_sum]
    simp only [conj_trivial, pow_two]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The geometric norm of a smooth finite high-mode sum is controlled by
its weighted coordinates, at every order and uniformly in the atlas. -/
theorem exists_uniform_hm_finsetSmoothEigenmodes_norm_le (s : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : LinkAtlas 2 hmSphere) (ι : Type*) (F : Finset ι) (c μ : ι → ℝ)
      (U : ι → SmoothHmTangentSection A) (b : ι → LinkJetL2 A 0),
      Orthonormal ℝ b → (∀ i, 4 ≤ μ i) →
      (∀ a i p, p ∈ (A.param i).source → μ a • (U a).val (A.param i p) =
        -(∑ J : Fin 2 → Fin 2, (linkChartMetric (A.param i) p)⁻¹ (J 0) (J 1) •
          hmChartJet (A.param i) (U a).val 2 p J) - (U a).val (A.param i p)) →
      (∀ i, (smoothHmTangentSectionJet A 0 (U i)).val = b i) →
      ‖smoothHmTangentSectionJet A s (finsetSmoothHmTangentSection A F c U)‖ ≤
        D * Real.sqrt (∑ i ∈ F, (μ i + 2) ^ s * (c i) ^ 2) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, zero_le_one, fun A _ F c μ U b hb _ _ hrep => ?_⟩
    simpa only [pow_zero, one_mul] using
      (norm_smoothHmTangentSectionJet_zero_finset_eigenmodes A F c U hb hrep).le
  | one =>
    refine ⟨1, zero_le_one, fun A _ F c μ U b hb hμ hU hrep => ?_⟩
    let ν := fun a => μ a + 2
    have hν (a) : 0 < ν a := by
      dsimp only [ν]
      linarith only [hμ a]
    have he (a : _) (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source) :
        ν a • (U a).val (A.param i p) = (U a).val (A.param i p) -
          ∑ j : Fin 3, hmTangentFrameJet (A.param i) (U a).val 2 (fun _ => j) p := by
      rw [Schauder.sum_hmTangentFrameJet_two A (U a).val hp]
      dsimp only [ν]
      rw [add_smul, hU a i p hp, two_smul]
      abel
    have hn : ‖smoothHmTangentSectionJet A 1 (finsetSmoothHmTangentSection A F c U)‖ ^ 2 =
        ∑ i ∈ F, (μ i + 2) * (c i) ^ 2 := by
      change ‖(smoothHmTangentSectionJet A 1 (finsetSmoothHmTangentSection A F c U)).val‖ ^ 2 = _
      rw [smoothHmTangentSectionJet_finset_val A 1 F c U]
      exact hm_orderOne_finset_eigenmode_normSq ν hν U he b hb hrep F c
    simp only [pow_one, one_mul, ← hn, Real.sqrt_sq (norm_nonneg _), le_refl]
  | more m hm _ =>
    obtain ⟨D, hD, hDm⟩ := hm
    obtain ⟨C, _, hC, _, hCm⟩ := exists_uniform_hmShiftedAngular_estimates 1 m
    refine ⟨C * (D + 1), mul_nonneg hC (add_nonneg hD zero_le_one), ?_⟩
    intro A ι F c μ U b hb hμ hU hrep
    let e (i : ι) := (μ i + 2) * c i
    let u := finsetSmoothHmTangentSection A F c U
    let v := finsetSmoothHmTangentSection A F e U
    let R : ℝ := Real.sqrt (∑ i ∈ F, (μ i + 2) ^ (m + 2) * (c i) ^ 2)
    have hImage (i : Fin A.count) (p : (A.param i).source) :
        v.val (A.param i p.val) = hmShiftedAngularAt A 1 u i p := by
      simpa only [hmShiftedAngularAt, one_smul] using
        shiftedAngular_finsetSmoothHmTangentSection A F c μ U hU i p
    have hJ := (hCm A u v hImage).1
    have hw : (∑ i ∈ F, (μ i + 2) ^ m * (e i) ^ 2) =
        ∑ i ∈ F, (μ i + 2) ^ (m + 2) * (c i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, mul_pow, pow_add, mul_assoc]
    have hv : ‖smoothHmTangentSectionJet A m v‖ ≤ D * R := by
      have h := hDm A ι F e μ U b hb hμ hU hrep
      simpa only [R, v, hw] using h
    have hu : ‖smoothHmTangentSectionJet A 0 u‖ ≤ R := by
      rw [norm_smoothHmTangentSectionJet_zero_finset_eigenmodes A F c U hb hrep]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun i _ => ?_
      have h := show 1 ≤ μ i + 2 by linarith only [hμ i]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h)
    change ‖smoothHmTangentSectionJet A (m + 2) u‖ ≤ C * (D + 1) * R
    exact hJ.trans (by
      calc
        _ ≤ C * (D * R + R) := mul_le_mul_of_nonneg_left (add_le_add hv hu) hC
        _ = _ := by ring)

end Schauder
