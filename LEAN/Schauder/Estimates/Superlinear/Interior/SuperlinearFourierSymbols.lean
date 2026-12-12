import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import Mathlib.Tactic

/-! The five frozen-coefficient symbols from Proposition 4.4. -/

namespace Schauder

open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The five types of output in the frozen-coefficient estimate. The vectors specify
the tangential coordinate directions when specialized to the manuscript. -/
inductive SuperlinearResolventTerm (V : Type*)
  | value
  | deriv (v : V)
  | angular
  | second (v w : V)
  | angularDeriv (v : V)

/-- The Fourier convention is the one in Tau Ceti, so differentiation has symbol
`2 * π * I * ξᵢ`. The parameter `b` denotes `a₀ * λ`. -/
def superlinearResolventSymbol (term : SuperlinearResolventTerm V) (b : ℝ) (ξ : V) : ℂ :=
  let t := 2 * Real.pi
  let S : ℝ := 1 + b + (t * ‖ξ‖) ^ 2
  (match term with
    | .value => 1
    | .deriv v => Complex.I * (t * inner ℝ v ξ : ℝ)
    | .angular => (b : ℂ)
    | .second v w => -(t * inner ℝ v ξ * (t * inner ℝ w ξ) : ℝ)
    | .angularDeriv v => Complex.I * (√b * (t * inner ℝ v ξ) : ℝ)) / (S : ℂ)

private def resolventProfile (term : SuperlinearResolventTerm V) (x : V) : ℝ :=
  let q := (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)
  match term with
  | .value | .angular => q
  | .deriv v | .angularDeriv v => inner ℝ v x * q
  | .second v w => inner ℝ w x * (inner ℝ v x * q)

private theorem contDiff_resolventProfile (term : SuperlinearResolventTerm V) :
    ContDiff ℝ ∞ (resolventProfile term) := by
  have h : ContDiff ℝ ∞ (fun x : V => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) :=
    TauCeti.contDiff_one_add_norm_sq_rpow _
  cases term with
  | value | angular => exact h
  | deriv v | angularDeriv v => exact (innerSL ℝ v).contDiff.mul h
  | second v w => exact (innerSL ℝ w).contDiff.mul ((innerSL ℝ v).contDiff.mul h)

private theorem exists_profile_derivative_bound (term : SuperlinearResolventTerm V) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ k (resolventProfile term) x‖ ≤
      A * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  have hlin (v : V) (i : ℕ) :
      ∃ C, ∀ x : V, ‖iteratedFDeriv ℝ i
          (fun x : V => inner ℝ v x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) x‖ ≤
        C * (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) + 1 / 2 - i / 2) := by
    simpa only [real_inner_comm] using
      TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le v (-1) i
  have h :
      ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (resolventProfile term) x‖ ≤
        C * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2) := by
    cases term with
    | value | angular =>
      obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le
        (E := V) (-1) k
      refine ⟨max C 0, fun x => (hC x).trans ?_⟩
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
        (by positivity) (le_max_right _ _)
    | deriv v | angularDeriv v =>
      obtain ⟨C, hC⟩ := hlin v k
      refine ⟨max C 0, fun x => (hC x).trans ?_⟩
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
        (by positivity) (le_max_right _ _)
    | second v w =>
      let f : V → ℝ := fun x => inner ℝ v x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)
      have hf : ContDiff ℝ k f := (innerSL ℝ v).contDiff.mul
        (TauCeti.contDiff_one_add_norm_sq_rpow _)
      obtain ⟨C, hC⟩ := (innerSL ℝ w).exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow
        hf (ρ := -1 + 1 / 2) (fun i _ => hlin v i)
      have heq : (fun x => f x • innerSL ℝ w x) = resolventProfile (.second v w) := by
        funext x
        simp [f, resolventProfile, innerSL_apply_apply, smul_eq_mul, mul_comm]
      rw [heq] at hC
      refine ⟨C, fun x => ?_⟩
      convert hC x using 3; ring
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

private def resolventAmplitude (term : SuperlinearResolventTerm V) (b : ℝ) : ℂ :=
  match term with
  | .value => ((1 + b)⁻¹ : ℝ)
  | .deriv _ => Complex.I * ((√(1 + b))⁻¹ : ℝ)
  | .angular => (b / (1 + b) : ℝ)
  | .second _ _ => -1
  | .angularDeriv _ => Complex.I * (√b / √(1 + b) : ℝ)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
private theorem norm_resolventAmplitude_le (term : SuperlinearResolventTerm V)
    {b : ℝ} (hb : 0 ≤ b) : ‖resolventAmplitude term b‖ ≤ 1 := by
  have h : 1 ≤ 1 + b := by linarith
  have hs : 1 ≤ √(1 + b) := by simpa using Real.sqrt_le_sqrt h
  cases term with
  | value =>
    rw [resolventAmplitude, Complex.norm_real]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ h
  | deriv v =>
    simp only [resolventAmplitude, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ hs
  | angular =>
    simp only [resolventAmplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b / (1 + b))]
    exact div_le_one₀ (by positivity) |>.mpr (by linarith)
  | second v w => simp [resolventAmplitude]
  | angularDeriv v =>
    simp only [resolventAmplitude, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ √b / √(1 + b))]
    exact div_le_one₀ (by positivity) |>.mpr (Real.sqrt_le_sqrt (by linarith))

private theorem superlinearResolventSymbol_eq_rescaled (term : SuperlinearResolventTerm V)
    {b : ℝ} (hb : 0 ≤ b) (x : V) :
    superlinearResolventSymbol term b x =
      resolventAmplitude term b * (resolventProfile term ((2 * Real.pi / √(1 + b)) • x) : ℂ) := by
  let s := √(1 + b)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  set t := 2 * Real.pi with ht
  have htpos : 0 < t := by rw [ht]; positivity
  have hscale : 0 < t / s := div_pos htpos hs
  have hS : 0 < s ^ 2 + (t * ‖x‖) ^ 2 := by positivity
  have hd : 1 + ‖(t / s) • x‖ ^ 2 = (s ^ 2 + (t * ‖x‖) ^ 2) / s ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hscale.le]
    field_simp
  have hq : (1 + ‖(t / s) • x‖ ^ 2) ^ (-1 : ℝ) =
      s ^ 2 / (s ^ 2 + (t * ‖x‖) ^ 2) := by
    rw [Real.rpow_neg_one, hd, inv_div]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hSC : ((s ^ 2 + (t * ‖x‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hsC' : (s : ℂ) ^ 2 + ((t : ℂ) * (‖x‖ : ℂ)) ^ 2 ≠ 0 := by exact_mod_cast hSC
  cases term <;>
    simp only [superlinearResolventSymbol, resolventProfile, resolventAmplitude, ← ht] <;>
    simp only [show √(1 + b) = s from rfl, hq, real_inner_smul_right] <;>
    simp only [← hs2, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_inv] <;>
    field_simp [hsC, hsC']

private theorem rescaled_order_zero_weight (k : ℕ) {c D : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D) (hcD : c ≤ D) (x : V) :
    c ^ k * (1 + ‖c • x‖ ^ 2) ^ (-(k : ℝ) / 2) ≤
      D ^ k * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hz : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hz' : 0 < 1 + ‖c • x‖ ^ 2 := by positivity
  have h : c * √(1 + ‖x‖ ^ 2) ≤ D * √(1 + ‖c • x‖ ^ 2) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hz'.le, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    have h1 : c ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hc.le hcD _
    have h2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (c * ‖x‖))]
  have hr (a : ℝ) (ha : 0 < a) :
      a ^ (-(k : ℝ) / 2) = (√a ^ k)⁻¹ := by
    rw [show -(k : ℝ) / 2 = (1 / 2 : ℝ) * -(k : ℝ) by ring,
      Real.rpow_mul ha.le, ← Real.sqrt_eq_rpow, Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast]
  rw [hr _ hz', hr _ hz]
  simp only [← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_iff₀ (Real.sqrt_pos.2 hz') (Real.sqrt_pos.2 hz)).2 h) _

/-- Each resolvent symbol has order zero with derivative constants uniform over all
nonnegative spectral parameters, including arbitrarily high angular eigenvalues. -/
theorem exists_uniform_superlinear_resolvent_symbol_bounds (term : SuperlinearResolventTerm V) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧ ∀ b : ℝ, 0 ≤ b →
      ContDiff ℝ ∞ (superlinearResolventSymbol term b) ∧
      ∀ k : ℕ, ∀ ξ : V, ‖iteratedFDeriv ℝ k (superlinearResolventSymbol term b) ξ‖ ≤
        A k * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  choose B hB hprofile using fun k => exists_profile_derivative_bound term k
  let D := 1 + 2 * Real.pi
  have hD : 1 ≤ D := by dsimp [D]; linarith [Real.pi_pos]
  refine ⟨fun k => B k * D ^ k, fun k => mul_nonneg (hB k) (pow_nonneg (by linarith) _), ?_⟩
  intro b hb
  let c := 2 * Real.pi / √(1 + b)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcD : c ≤ D := by
    have hs : 1 ≤ √(1 + b) := by simpa using Real.sqrt_le_sqrt (show 1 ≤ 1 + b by linarith)
    dsimp [c, D]
    exact (div_le_self (by positivity) hs).trans (by linarith)
  let P : V → ℂ := Complex.ofRealCLM ∘ resolventProfile term
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp (contDiff_resolventProfile _)
  have hQ : ContDiff ℝ ∞ (fun x : V => P (c • x)) := hP.comp (contDiff_id.const_smul c)
  have hsym : superlinearResolventSymbol term b =
      fun x => resolventAmplitude term b • P (c • x) :=
    funext (superlinearResolventSymbol_eq_rescaled term hb)
  rw [hsym]
  refine ⟨hQ.const_smul _, fun k ξ => ?_⟩
  have hQk : ContDiff ℝ k (fun x : V => P (c • x)) := hQ.of_le (by simp)
  have hPk : ContDiff ℝ k P := hP.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' hQk.contDiffAt, norm_smul,
    iteratedFDeriv_comp_const_smul c hPk, norm_smul, norm_pow, Real.norm_of_nonneg hc.le]
  have hPnorm : ‖iteratedFDeriv ℝ k P (c • ξ)‖ = ‖iteratedFDeriv ℝ k (resolventProfile term) (c • ξ)‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((contDiff_resolventProfile term).contDiffAt) (by simp)
  rw [hPnorm]
  calc
    _ ≤ c ^ k * ‖iteratedFDeriv ℝ k (resolventProfile term) (c • ξ)‖ :=
      mul_le_of_le_one_left (by positivity) (norm_resolventAmplitude_le term hb)
    _ ≤ c ^ k * (B k * (1 + ‖c • ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) := by gcongr; exact hprofile k _
    _ = B k * (c ^ k * (1 + ‖c • ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) := by ring
    _ ≤ B k * (D ^ k * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (rescaled_order_zero_weight k hc hD hcD ξ) (hB k)
    _ = _ := by ring

end

end Schauder
