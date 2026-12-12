import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! Finite spectral coefficient bounds pass from smooth sections to geometric Sobolev completions. -/

namespace Schauder

open Set
open scoped BigOperators InnerProductSpace

/-- A uniform bound on a finite weighted coefficient sum over the smooth
sections extends to every element of the completed Sobolev space. -/
theorem sum_weighted_sq_value_coeff_le_of_smooth
    {l d s : ℕ} {Γ : Set (Vec d)} {ι : Type*}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (w : ι → ℝ) (b : ι → LinkJetL2 A 0) (F : Finset ι) (C : ℝ)
    (h : ∀ v : SmoothNormalSection A,
      (∑ i ∈ F, w i * ⟪b i, (smoothLinkSobolev A hsphere 0 v).val⟫_ℝ ^ 2) ≤
        (C * ‖smoothLinkSobolev A hsphere s v‖) ^ 2)
    (u : LinkSobolev A s) :
    (∑ i ∈ F, w i * ⟪b i, lowerLinkJet A (Nat.zero_le s) u⟫_ℝ ^ 2) ≤ (C * ‖u‖) ^ 2 := by
  let R : LinkJetL2 A s →L[ℝ] LinkJetL2 A 0 := restrictLinkJetCLM A (Nat.zero_le s)
  let lhs (v : LinkJetL2 A s) : ℝ := ∑ i ∈ F, w i * ⟪b i, R v⟫_ℝ ^ 2
  let rhs (v : LinkJetL2 A s) : ℝ := (C * ‖v‖) ^ 2
  have hleft : Continuous lhs :=
    continuous_finsetSum F fun i _ => continuous_const.mul
      ((continuous_const.inner R.continuous).pow 2)
  have hright : Continuous rhs := (continuous_const.mul continuous_norm).pow 2
  have hcore : smoothLinkJets A s ⊆ {v | lhs v ≤ rhs v} := by
    intro v hv
    obtain ⟨z, hz⟩ := hv
    have heq := smoothLinkSobolev_eq_of_ae A hsphere z hz
    change (∑ i ∈ F, w i * ⟪b i, restrictLinkJetCLM A (Nat.zero_le s) v⟫_ℝ ^ 2) ≤
      (C * ‖v‖) ^ 2
    rw [← heq, restrictLinkJetCLM_eq_lowerLinkJet, lowerLinkJet_smoothLinkSobolev]
    exact h z
  have hu : u.val ∈ closure (smoothLinkJets A s) := by
    rw [← span_smoothLinkJets_eq A hsphere s]
    exact u.property
  rw [← restrictLinkJetCLM_eq_lowerLinkJet]
  exact closure_minimal hcore (isClosed_le hleft hright) hu

/-- Shifting the nonnegative spectrum from one to `M ≥ 1` preserves
the square-root weights of every integer Sobolev order. -/
theorem sqrt_one_add_pow_le_sqrt_shifted_pow {M μ : ℝ} (hM : 1 ≤ M) (hμ : 0 ≤ μ)
    (s : ℕ) :
    Real.sqrt ((1 + μ) ^ s) ≤ Real.sqrt ((M + μ) ^ s) ∧
      Real.sqrt ((M + μ) ^ s) ≤ Real.sqrt (M ^ s) * Real.sqrt ((1 + μ) ^ s) := by
  have hbase : 0 ≤ 1 + μ := by positivity
  have hshift : 0 ≤ M + μ := add_nonneg (zero_le_one.trans hM) hμ
  have hupper : M + μ ≤ M * (1 + μ) := by
    calc
      M + μ ≤ M + M * μ := add_le_add le_rfl (le_mul_of_one_le_left hμ hM)
      _ = M * (1 + μ) := by rw [mul_add, mul_one]
  refine ⟨Real.sqrt_le_sqrt (pow_le_pow_left₀ hbase (add_le_add hM le_rfl) s), ?_⟩
  calc
    _ ≤ Real.sqrt ((M * (1 + μ)) ^ s) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hshift hupper s)
    _ = _ := by rw [mul_pow, Real.sqrt_mul (pow_nonneg (zero_le_one.trans hM) s)]

end Schauder
