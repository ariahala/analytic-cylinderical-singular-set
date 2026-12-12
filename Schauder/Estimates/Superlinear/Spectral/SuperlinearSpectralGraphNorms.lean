import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralWeights

/-! Comparison of the graph weights with the shifted Sobolev weights. -/

namespace Schauder

open scoped ENNReal

noncomputable section

private theorem exists_comparable_angular_weighted_value (w v : ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hlo : ∀ i, w i ≤ v i)
    (hhi : ∀ i, v i ≤ K * w i) {z W : CountableAngularModes}
    (hW : ∀ i, W i = (w i : ℂ) * z i) :
    ∃ Z : CountableAngularModes, (∀ i, Z i = (v i : ℂ) * z i) ∧
      ‖W‖ ≤ ‖Z‖ ∧ ‖Z‖ ≤ K * ‖W‖ := by
  let f (i : ℕ) : ℂ := (v i : ℂ) * z i
  have hwNorm (i : ℕ) : ‖W i‖ = w i * ‖z i‖ := by
    rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  have hfNorm (i : ℕ) : ‖f i‖ = v i * ‖z i‖ := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hw i).trans (hlo i))]
  have hkNorm (i : ℕ) : ‖(K • W : CountableAngularModes) i‖ = K * (w i * ‖z i‖) := by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hK, hwNorm]
  have hup (i : ℕ) : ‖f i‖ ≤ ‖(K • W : CountableAngularModes) i‖ := by
    rw [hfNorm, hkNorm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hhi i) (norm_nonneg _)
  let Z : CountableAngularModes := ⟨f, (lp.memℓp (K • W)).mono' hup⟩
  refine ⟨Z, fun i => rfl, lp.norm_mono (by norm_num) ?_, ?_⟩
  · intro i
    change ‖W i‖ ≤ ‖f i‖
    rw [hwNorm, hfNorm]
    exact mul_le_mul_of_nonneg_right (hlo i) (norm_nonneg _)
  · have h := lp.norm_mono (x := Z) (y := K • W) (by norm_num) hup
    simpa only [norm_smul, Real.norm_of_nonneg hK] using h

/-- Two extra spectral Sobolev orders are equivalent to the angular graph
norm on the positive block. The shifted weight is λ+c, with c=k for the
geometric Jacobi operator. -/
theorem exists_superlinear_shifted_sobolev_weight {gap c : ℝ} (hgap : 0 < gap)
    (hc : 0 ≤ c) (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
    {z Az : CountableAngularModes} (hAz : ∀ i, Az i = (eigen i : ℂ) * z i) :
    ∃ Z : CountableAngularModes, (∀ i, Z i = ((eigen i + c : ℝ) : ℂ) * z i) ∧
      ‖Az‖ ≤ ‖Z‖ ∧ ‖Z‖ ≤ (1 + c / gap) * ‖Az‖ := by
  have h (i : ℕ) := superlinear_spectral_weight_comparison hgap hc (heigen i)
  exact exists_comparable_angular_weighted_value eigen (fun i => eigen i + c)
    (by positivity) (fun i => hgap.le.trans (heigen i)) (fun i => (h i).1) (fun i => (h i).2.1) hAz

/-- The corresponding comparison for one extra angular derivative. -/
theorem exists_superlinear_shifted_sobolev_sqrt_weight {gap c : ℝ} (hgap : 0 < gap)
    (hc : 0 ≤ c) (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
    {z Az : CountableAngularModes} (hAz : ∀ i, Az i = (Real.sqrt (eigen i) : ℂ) * z i) :
    ∃ Z : CountableAngularModes, (∀ i, Z i = (Real.sqrt (eigen i + c) : ℂ) * z i) ∧
      ‖Az‖ ≤ ‖Z‖ ∧ ‖Z‖ ≤ √(1 + c / gap) * ‖Az‖ := by
  have h (i : ℕ) := superlinear_spectral_weight_comparison hgap hc (heigen i)
  exact exists_comparable_angular_weighted_value (fun i => √(eigen i)) (fun i => √(eigen i + c))
    (Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2) hAz

/-- Membership in the graph domain of the shifted Jacobi operator is
equivalent to finiteness of the spectral weight for two extra orders. -/
theorem memℓp_superlinear_shifted_sobolev_weight_iff {gap c : ℝ} (hgap : 0 < gap)
    (hc : 0 ≤ c) (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i) (z : CountableAngularModes) :
    Memℓp (fun i => ((eigen i + c : ℝ) : ℂ) * z i) 2 ↔
      Memℓp (fun i => (eigen i : ℂ) * z i) 2 := by
  constructor
  · intro h
    apply h.mono'
    intro i
    have he : 0 ≤ eigen i := hgap.le.trans (heigen i)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg he,
      Real.norm_of_nonneg (add_nonneg he hc)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (norm_nonneg _)
  · intro h
    let Az : CountableAngularModes := ⟨fun i => (eigen i : ℂ) * z i, h⟩
    obtain ⟨Z, hZ, _, _⟩ := exists_superlinear_shifted_sobolev_weight hgap hc eigen heigen
      (Az := Az) (fun _ => rfl)
    exact (funext hZ) ▸ lp.memℓp Z

/-- The square-root graph domain is the spectral space with one extra order. -/
theorem memℓp_superlinear_shifted_sobolev_sqrt_weight_iff {gap c : ℝ} (hgap : 0 < gap)
    (hc : 0 ≤ c) (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i) (z : CountableAngularModes) :
    Memℓp (fun i => (Real.sqrt (eigen i + c) : ℂ) * z i) 2 ↔
      Memℓp (fun i => (Real.sqrt (eigen i) : ℂ) * z i) 2 := by
  constructor
  · intro h
    apply h.mono'
    intro i
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right hc)) (norm_nonneg _)
  · intro h
    let Az : CountableAngularModes := ⟨fun i => (Real.sqrt (eigen i) : ℂ) * z i, h⟩
    obtain ⟨Z, hZ, _, _⟩ := exists_superlinear_shifted_sobolev_sqrt_weight hgap hc eigen heigen
      (Az := Az) (fun _ => rfl)
    exact (funext hZ) ▸ lp.memℓp Z

end

end Schauder
