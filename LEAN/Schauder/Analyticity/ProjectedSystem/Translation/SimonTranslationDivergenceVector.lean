import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceEstimate
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceGram

/-! # Gram-normalized estimates for the translation Taylor divergence -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

variable {l d k m n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 5

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- One chart radius suffices for every translation test in the standard
orthonormal basis. Reconstructing the negative inverse-Gram vector of their
weighted divergences preserves the quadratic size and two-input bounds. -/
theorem exists_simonTranslationDivergenceVector_estimate (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (v : P → NormalSection Γ) (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    ∃ M : Fin (n+1) → Fin (finrank ℝ (Vec d)) → SimonFluxChartInputs D ι m → ℝ,
      ∃ K ≥ 0, ∃ δ > 0,
      (∀ j i, AnalyticOnNhd ℝ (M j i) (ball 0 δ) ∧ M j i 0 = 0 ∧ fderiv ℝ (M j i) 0 = 0) ∧
      (∀ j i u, ‖u‖ < δ →
        (∀ c x, x ∈ closedBall (D.center c) (D.radius c) → ∀ a,
          ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u c a)).re : ℂ) =
            chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u c a)) →
        M j i u = simonTranslationTaylorMoment D v hk j ((stdOrthonormalBasis ℝ (Vec d)) i)
          (fun c x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u c) x)) ∧
      let V := fun Z => simonTranslationDivergenceGram A hs hl hcone
        (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) Z)
      ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ)
        (u z : Point N → SimonFluxChartInputs D ι m × (Fin (n+1) → SimonFluxChartInputs D ι m)),
        0 ≤ B → B < δ → 0 ≤ Δ →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
        cylHolder α R (fun p => V (u p)) ≤ ENNReal.ofReal (K * B^2) ∧
        cylHolder α R (fun p => V (u p) - V (z p)) ≤ ENNReal.ofReal (K * B * Δ) := by
  classical
  let I := Fin (finrank ℝ (Vec d))
  let T := simonTranslationDivergenceGram A hs hl hcone
  choose M C hC t ht hM hvalue hEst using fun i : I =>
    exists_simonTranslationDivergence_estimate D v hk hm e ((stdOrthonormalBasis ℝ (Vec d)) i)
      hr F hF hEval
  have hNear : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : I, x ∈ ball 0 (t i) :=
    eventually_all.2 fun i => ball_mem_nhds 0 (ht i)
  obtain ⟨δ,hδ,hAll⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  have hlt {b : ℝ} (hb : 0 ≤ b) (hbδ : b < δ) (i : I) : b < t i := by
    have hball : b ∈ ball 0 δ := mem_ball_zero_iff.mpr ((Real.norm_of_nonneg hb).trans_lt hbδ)
    exact (Real.norm_of_nonneg hb).symm.trans_lt (mem_ball_zero_iff.mp (hAll b hball i))
  let C₀ := ∑ i, C i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => hC i
  have hmajor (i : I) : C i ≤ C₀ := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  refine ⟨fun j i => M i j,(2*‖T‖)*C₀,by positivity,δ,hδ,?_,?_,?_⟩
  · intro j i
    refine ⟨?_,(hM i j).2⟩
    exact fun u hu => (hM i j).1 u (mem_ball_zero_iff.mpr
      (hlt (norm_nonneg u) (mem_ball_zero_iff.mp hu) i))
  · intro j i u hu
    exact hvalue i j u (hlt (norm_nonneg u) hu i)
  · intro V N α R B Δ u z hB hbδ hΔ hu hz huz
    let Q i := simonScaledEulerFlux (k-1) (M i) (fun _ => 0)
    have h (i : I) := hEst i α R B Δ u z hB (hlt hB hbδ i) hΔ hu hz huz
    have hsize (i : I) : cylHolder α R (fun p => Q i (u p)) ≤ ENNReal.ofReal (C₀*B^2) :=
      (h i).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmajor i) (sq_nonneg B)))
    have hdiff (i : I) : cylHolder α R (fun p => Q i (u p) - Q i (z p)) ≤
        ENNReal.ofReal (C₀*B*Δ) := (h i).2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmajor i) hB) hΔ))
    constructor
    · exact (cylHolder_translationDivergenceGram_le A hs hl hcone α R (C₀*B^2)
        (mul_nonneg hC₀ (sq_nonneg B)) (fun p i => Q i (u p)) hsize).trans_eq
        (by simp only [T,mul_assoc])
    · have hbound := cylHolder_translationDivergenceGram_le A hs hl hcone α R (C₀*B*Δ)
        (mul_nonneg (mul_nonneg hC₀ hB) hΔ) (fun p i => Q i (u p) - Q i (z p)) hdiff
      have heq (p : Point N) : V (u p) - V (z p) = T (fun i => Q i (u p) - Q i (z p)) :=
        (T.map_sub (fun i => Q i (u p)) (fun i => Q i (z p))).symm
      simp_rw [heq]
      exact hbound.trans_eq (by simp only [T,mul_assoc])

end
end Schauder.Analyticity
