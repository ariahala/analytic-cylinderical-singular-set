import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution

/-!
# Hölder bounds for the tangential convolution remainder
-/

namespace Schauder.Analyticity

open MeasureTheory
open scoped NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_mollifierIntegral_le (ℓ : ℝ) (K : Vec n → ℝ) (f : Vec n → E)
    (hK : IntegrableOn K (Metric.closedBall 0 ℓ))
    (hf : IntegrableOn (fun a => K a • f a) (Metric.closedBall 0 ℓ))
    (hK₀ : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hK₁ : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    {C : ℝ} (hC : ∀ a ∈ Metric.closedBall 0 ℓ, ‖f a‖ ≤ C) :
    ‖∫ a in Metric.closedBall 0 ℓ, K a • f a‖ ≤ C := by
  calc
    _ ≤ ∫ a in Metric.closedBall 0 ℓ, ‖K a • f a‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ a in Metric.closedBall 0 ℓ, K a * C := by
      apply setIntegral_mono_on hf.norm (hK.mul_const C) measurableSet_closedBall
      intro a ha
      rw [norm_smul, Real.norm_of_nonneg (hK₀ a ha)]
      exact mul_le_mul_of_nonneg_left (hC a ha) (hK₀ a ha)
    _ = _ := by rw [integral_mul_const, hK₁, one_mul]

/-- A nonnegative kernel of mass one controls the uniform convolution error by
its support radius and the Hölder seminorm of the error by twice the data bound. -/
theorem tangentialConvolve_remainder_bounds (α B : ℝ≥0) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (K : Vec n → ℝ) (hK : Continuous K)
    (hK₀ : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hK₁ : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {u : Point n → E}
    (hu : ContinuousOn u (cylinder n S))
    (hHolder : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    (∀ p ∈ cylinder n R, ‖u p - tangentialConvolve ℓ K u p‖ ≤ (B : ℝ) * ℓ ^ (α : ℝ)) ∧
    (∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      ‖(u p - tangentialConvolve ℓ K u p) - (u q - tangentialConvolve ℓ K u q)‖ ≤
        2 * (B : ℝ) * jointDist p q ^ (α : ℝ)) := by
  let D := Metric.closedBall (0 : Vec n) ℓ
  let F (p : Point n) (a : Vec n) := K a • u (spineRescale a 1 p)
  have hmassK : (∫ a in D, K a) = 1 := hK₁
  have hKint : IntegrableOn K D :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hK.continuousOn
  have hF (p : Point n) (hp : p ∈ cylinder n R) : IntegrableOn (F p) D :=
    integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp
  have hR : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  have hmem (p : Point n) (hp : p ∈ cylinder n R) : p ∈ cylinder n S :=
    ⟨⟨hp.1.1, hp.1.2.trans_le hR⟩, Metric.ball_subset_ball hR hp.2⟩
  have hnorm (a : Vec n) (ha : a ∈ D) : ‖a‖ ≤ ℓ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, D] using ha
  have hshift (a : Vec n) (ha : a ∈ D) (p : Point n) (hp : p ∈ cylinder n R) :
      spineRescale a 1 p ∈ cylinder n S := by
    apply mapsTo_spineRescale_cylinder a zero_lt_one _ hp
    rw [one_mul]
    exact (add_le_add (hnorm a ha) (le_refl R)).trans hfit
  have hdist (a : Vec n) (p : Point n) : jointDist p (spineRescale a 1 p) = ‖a‖ := by
    have h : p.2 - (a + p.2) = -a := by abel
    simp only [jointDist, spineRescale, one_mul, one_smul, sub_self, abs_zero, zero_add, h, norm_neg]
  constructor
  · intro p hp
    have hc : IntegrableOn (fun a => K a • u p) D := hKint.smul_const (u p)
    have hI : IntegrableOn (fun a => K a • (u p - u (spineRescale a 1 p))) D := by
      simpa only [IntegrableOn, F, smul_sub] using hc.sub' (hF p hp)
    have hrepr : u p - tangentialConvolve ℓ K u p =
        ∫ a in D, K a • (u p - u (spineRescale a 1 p)) := by
      change u p - (∫ a in D, F p a) = _
      have hmass : (∫ a in D, K a • u p) = u p := by
        rw [integral_smul_const, hmassK, one_smul]
      calc
        _ = (∫ a in D, K a • u p) - ∫ a in D, F p a := by rw [hmass]
        _ = _ := by
          rw [← integral_sub hc (hF p hp)]
          simp only [F, smul_sub]
    rw [hrepr]
    apply norm_mollifierIntegral_le ℓ K _ hKint hI hK₀ hK₁
    intro a ha
    have h := hHolder p (hmem p hp) (spineRescale a 1 p) (hshift a ha p hp)
    rw [hdist] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hnorm a ha) α.coe_nonneg) B.coe_nonneg)
  · intro p hp q hq
    have hI : IntegrableOn
        (fun a => K a • (u (spineRescale a 1 p) - u (spineRescale a 1 q))) D := by
      simpa only [IntegrableOn, F, smul_sub] using (hF p hp).sub' (hF q hq)
    have hrepr : tangentialConvolve ℓ K u p - tangentialConvolve ℓ K u q =
        ∫ a in D, K a • (u (spineRescale a 1 p) - u (spineRescale a 1 q)) := by
      change (∫ a in D, F p a) - (∫ a in D, F q a) = _
      rw [← integral_sub (hF p hp) (hF q hq)]
      simp only [F, smul_sub]
    have hconv : ‖tangentialConvolve ℓ K u p - tangentialConvolve ℓ K u q‖ ≤
        (B : ℝ) * jointDist p q ^ (α : ℝ) := by
      rw [hrepr]
      apply norm_mollifierIntegral_le ℓ K _ hKint hI hK₀ hK₁
      intro a ha
      have h := hHolder (spineRescale a 1 p) (hshift a ha p hp)
        (spineRescale a 1 q) (hshift a ha q hq)
      simpa only [jointDist_spineRescale a zero_le_one, one_mul] using h
    calc
      _ = ‖(u p - u q) - (tangentialConvolve ℓ K u p - tangentialConvolve ℓ K u q)‖ := by
        congr 1
        abel
      _ ≤ ‖u p - u q‖ + ‖tangentialConvolve ℓ K u p - tangentialConvolve ℓ K u q‖ :=
        norm_sub_le _ _
      _ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ) + (B : ℝ) * jointDist p q ^ (α : ℝ) :=
        add_le_add (hHolder p (hmem p hp) q (hmem q hq)) hconv
      _ = _ := by ring

end Schauder.Analyticity
