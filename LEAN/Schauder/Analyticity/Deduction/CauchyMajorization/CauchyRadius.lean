import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss of radius in the tangential factorial estimate

The radius step is shared by the minimal-submanifold and harmonic-map
arguments. At order `p`, use one `(p + 1)`st of the available distance
to the outer radius.
-/

namespace Schauder.Analyticity

/-- The two distance bounds in the Cauchy majorization argument. The first
controls the same-order terms and the second pays for the loss of one
inverse distance in the lower-order term. -/
theorem cauchyRadius_step {S R : ℝ} (hR : R < S) {p : ℕ} (hp : 0 < p) :
    let R' := R + (S - R) / ((p : ℝ) + 1)
    R < R' ∧ R' < S ∧
      (S - R) ^ p ≤ Real.exp 1 * (S - R') ^ p ∧
      (S - R) ^ p ≤ Real.exp 1 * (p : ℝ) * (R' - R) * (S - R') ^ (p - 1) := by
  let R' := R + (S - R) / ((p : ℝ) + 1)
  change R < R' ∧ R' < S ∧
    (S - R) ^ p ≤ Real.exp 1 * (S - R') ^ p ∧
    (S - R) ^ p ≤ Real.exp 1 * (p : ℝ) * (R' - R) * (S - R') ^ (p - 1)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hSR : 0 < S - R := sub_pos.mpr hR
  have hstep : 0 < R' - R := by
    dsimp [R']
    rw [add_sub_cancel_left]
    positivity
  have hstep_eq : (p : ℝ) * (R' - R) = S - R' := by
    dsimp [R']
    field_simp
    ring
  have hdist : 0 < S - R' := by
    rw [← hstep_eq]
    positivity
  have hfactor : S - R = (1 + (p : ℝ)⁻¹) * (S - R') := by
    dsimp [R']
    field_simp
    ring
  have hpower : (S - R) ^ p ≤ Real.exp 1 * (S - R') ^ p := by
    rw [hfactor, mul_pow]
    exact mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)
  refine ⟨sub_pos.mp hstep, sub_pos.mp hdist, hpower, ?_⟩
  calc
    (S - R) ^ p ≤ Real.exp 1 * (S - R') ^ p := hpower
    _ = Real.exp 1 * ((p : ℝ) * (R' - R)) * (S - R') ^ (p - 1) := by
      rw [hstep_eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
    _ = Real.exp 1 * (p : ℝ) * (R' - R) * (S - R') ^ (p - 1) := by ring

/-- The multiplier used to normalize the bound for derivatives of order `p`. -/
noncomputable def cauchyRadiusWeight (S : ℝ) (p : ℕ) (R : ℝ) : ℝ :=
  (S - R) ^ p / (p.factorial : ℝ)

theorem cauchyRadius_weight_step {S R : ℝ} (hR : R < S) {p : ℕ} (hp : 0 < p) :
    let T := R + (S - R) / ((p : ℝ) + 1)
    cauchyRadiusWeight S p R ≤ Real.exp 1 * cauchyRadiusWeight S p T ∧
      cauchyRadiusWeight S p R / (T - R) ≤
        Real.exp 1 * cauchyRadiusWeight S (p - 1) T := by
  dsimp only
  let T := R + (S - R) / ((p : ℝ) + 1)
  have ⟨hRT, hTS, hpow, hlower⟩ := cauchyRadius_step hR hp
  change R < T at hRT
  change (S - R) ^ p ≤ Real.exp 1 * (S - T) ^ p at hpow
  change (S - R) ^ p ≤ Real.exp 1 * (p : ℝ) * (T - R) * (S - T) ^ (p - 1) at hlower
  change cauchyRadiusWeight S p R ≤ Real.exp 1 * cauchyRadiusWeight S p T ∧
    cauchyRadiusWeight S p R / (T - R) ≤ Real.exp 1 * cauchyRadiusWeight S (p - 1) T
  constructor
  · rw [cauchyRadiusWeight, cauchyRadiusWeight, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hpow (by positivity)
  · have hfac : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
      cases p with
      | zero => omega
      | succ p => simp [Nat.factorial_succ]
    have hTR : 0 < T - R := sub_pos.mpr hRT
    rw [cauchyRadiusWeight, cauchyRadiusWeight, div_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [hfac]
    calc
      (S - R) ^ p * ((p - 1).factorial : ℝ)
          ≤ (Real.exp 1 * (p : ℝ) * (T - R) * (S - T) ^ (p - 1)) *
              ((p - 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hlower (by positivity)
      _ = _ := by ring

/-- Order zero is measured on the outer cylinder. At positive orders use
the supremum of the radius-weighted derivative estimate. -/
noncomputable def cauchyRadiusCoefficient (N : ℕ → ℝ → ℝ) (inner outer : ℝ)
    (p : ℕ) : ℝ :=
  if p = 0 then N 0 outer
  else sSup ((fun R => cauchyRadiusWeight outer p R * N p R) '' Set.Ico inner outer)

/-- Each radius-weighted bound is controlled by its corresponding coefficient. -/
theorem le_cauchyRadiusCoefficient {N : ℕ → ℝ → ℝ} {inner outer R : ℝ}
    (hR : R ∈ Set.Ico inner outer)
    (hzero : ∀ R ∈ Set.Ico inner outer, N 0 R ≤ N 0 outer)
    (hfinite : ∀ p : ℕ, 0 < p →
      BddAbove ((fun R => cauchyRadiusWeight outer p R * N p R) '' Set.Ico inner outer))
    (p : ℕ) : cauchyRadiusWeight outer p R * N p R ≤
      cauchyRadiusCoefficient N inner outer p := by
  by_cases hp : p = 0
  · subst p
    simpa [cauchyRadiusWeight, cauchyRadiusCoefficient] using hzero R hR
  · simp only [cauchyRadiusCoefficient, hp, ite_false]
    exact le_csSup (hfinite p (Nat.pos_of_ne_zero hp)) ⟨R, hR, rfl⟩

/-- Absorb the same-order term of the localized estimate uniformly in the
order. The bound `M p` is the majorant for the weighted nonlinear remainder
at radius `T`; its application depends on the equation. -/
theorem cauchyRadius_absorb
    {N remainder : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {inner outer θ C : ℝ}
    (hinner : inner < outer) (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (hsmall : Real.exp 1 * θ ≤ 1 / 2)
    (hN : ∀ p R, R ∈ Set.Ico inner outer → 0 ≤ N p R)
    (hzero : ∀ R ∈ Set.Ico inner outer, N 0 R ≤ N 0 outer)
    (hfinite : ∀ p : ℕ, 0 < p →
      BddAbove ((fun R => cauchyRadiusWeight outer p R * N p R) '' Set.Ico inner outer))
    (hrem : ∀ p : ℕ, 0 < p → ∀ T ∈ Set.Ico inner outer,
      0 ≤ remainder p T ∧ cauchyRadiusWeight outer p T * remainder p T ≤ M p)
    (hrec : ∀ p : ℕ, 0 < p → ∀ R ∈ Set.Ico inner outer, ∀ T ∈ Set.Ico inner outer, R < T →
      N p R ≤ θ * N p T + C / (T - R) * N (p - 1) T + remainder p T)
    {p : ℕ} (hp : 0 < p) :
    cauchyRadiusCoefficient N inner outer p ≤
      2 * Real.exp 1 * (C * cauchyRadiusCoefficient N inner outer (p - 1) + M p) := by
  let a := cauchyRadiusCoefficient N inner outer
  let w := cauchyRadiusWeight outer
  let E := Real.exp 1
  have hE : 0 ≤ E := Real.exp_nonneg 1
  have hI : inner ∈ Set.Ico inner outer := ⟨le_rfl, hinner⟩
  have hweight (q : ℕ) {R : ℝ} (hR : R ∈ Set.Ico inner outer) : 0 ≤ w q R := by
    have := sub_pos.mpr hR.2
    dsimp [w, cauchyRadiusWeight]
    positivity
  have hcoeff (q : ℕ) {R : ℝ} (hR : R ∈ Set.Ico inner outer) :
      w q R * N q R ≤ a q :=
    le_cauchyRadiusCoefficient hR hzero hfinite q
  have ha : 0 ≤ a p :=
    (mul_nonneg (hweight p hI) (hN p inner hI)).trans (hcoeff p hI)
  have hbound : a p ≤ E * θ * a p + E * C * a (p - 1) + E * M p := by
    change cauchyRadiusCoefficient N inner outer p ≤ _
    conv_lhs => simp only [cauchyRadiusCoefficient, Nat.ne_of_gt hp, ite_false]
    refine csSup_le ?_ ?_
    · exact ⟨w p inner * N p inner, ⟨inner, hI, rfl⟩⟩
    rintro _ ⟨R, hR, rfl⟩
    let T := R + (outer - R) / ((p : ℝ) + 1)
    obtain ⟨hRT, hTouter, _, _⟩ := cauchyRadius_step hR.2 hp
    change R < T at hRT
    change T < outer at hTouter
    have hT : T ∈ Set.Ico inner outer := ⟨hR.1.trans hRT.le, hTouter⟩
    obtain ⟨hw, hwprev⟩ := cauchyRadius_weight_step hR.2 hp
    change w p R ≤ E * w p T at hw
    change w p R / (T - R) ≤ E * w (p - 1) T at hwprev
    obtain ⟨hrem₀, hremM⟩ := hrem p hp T hT
    have hprincipal : w p R * N p T ≤ E * a p := by
      calc
        w p R * N p T ≤ (E * w p T) * N p T :=
          mul_le_mul_of_nonneg_right hw (hN p T hT)
        _ = E * (w p T * N p T) := mul_assoc _ _ _
        _ ≤ E * a p := mul_le_mul_of_nonneg_left (hcoeff p hT) hE
    have hlower : w p R / (T - R) * N (p - 1) T ≤ E * a (p - 1) := by
      calc
        w p R / (T - R) * N (p - 1) T ≤ (E * w (p - 1) T) * N (p - 1) T :=
          mul_le_mul_of_nonneg_right hwprev (hN (p - 1) T hT)
        _ = E * (w (p - 1) T * N (p - 1) T) := mul_assoc _ _ _
        _ ≤ E * a (p - 1) := mul_le_mul_of_nonneg_left (hcoeff (p - 1) hT) hE
    have herror : w p R * remainder p T ≤ E * M p := by
      calc
        w p R * remainder p T ≤ (E * w p T) * remainder p T :=
          mul_le_mul_of_nonneg_right hw hrem₀
        _ = E * (w p T * remainder p T) := mul_assoc _ _ _
        _ ≤ E * M p := mul_le_mul_of_nonneg_left hremM hE
    calc
      w p R * N p R ≤
          w p R * (θ * N p T + C / (T - R) * N (p - 1) T + remainder p T) :=
        mul_le_mul_of_nonneg_left (hrec p hp R hR T hT hRT) (hweight p hR)
      _ = θ * (w p R * N p T) + C * (w p R / (T - R) * N (p - 1) T) +
            w p R * remainder p T := by ring
      _ ≤ θ * (E * a p) + C * (E * a (p - 1)) + E * M p :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprincipal hθ)
          (mul_le_mul_of_nonneg_left hlower hC)) herror
      _ = _ := by ring
  change a p ≤ 2 * E * (C * a (p - 1) + M p)
  have hsmall' : E * θ * a p ≤ (1 / 2) * a p := mul_le_mul_of_nonneg_right hsmall ha
  linarith only [hbound, hsmall']

/-- A geometric bound on the auxiliary coefficients becomes a factorial bound
at the inner radius. With outer radius `3/4` and inner radius `1/2` this
multiplies the geometric rate by four. -/
theorem factorial_bound_of_cauchyRadiusCoefficient
    {N : ℕ → ℝ → ℝ} {inner outer A K : ℝ} (hinner : inner < outer)
    (hzero : ∀ R ∈ Set.Ico inner outer, N 0 R ≤ N 0 outer)
    (hfinite : ∀ p : ℕ, 0 < p →
      BddAbove ((fun R => cauchyRadiusWeight outer p R * N p R) '' Set.Ico inner outer))
    (hbound : ∀ p, cauchyRadiusCoefficient N inner outer p ≤ A * K ^ p)
    (p : ℕ) : N p inner ≤ A * (K / (outer - inner)) ^ p * (p.factorial : ℝ) := by
  have hdist : 0 < outer - inner := sub_pos.mpr hinner
  have hpow : 0 < (outer - inner) ^ p := pow_pos hdist p
  have hfac : 0 < (p.factorial : ℝ) := by positivity
  have ha := (le_cauchyRadiusCoefficient
    (show inner ∈ Set.Ico inner outer from ⟨le_rfl, hinner⟩) hzero hfinite p).trans (hbound p)
  apply (mul_le_mul_iff_right₀ hpow).mp
  calc
    (outer - inner) ^ p * N p inner =
        (cauchyRadiusWeight outer p inner * N p inner) * (p.factorial : ℝ) := by
      rw [cauchyRadiusWeight]
      field_simp
    _ ≤ (A * K ^ p) * (p.factorial : ℝ) := mul_le_mul_of_nonneg_right ha hfac.le
    _ = (outer - inner) ^ p * (A * (K / (outer - inner)) ^ p * (p.factorial : ℝ)) := by
      rw [div_pow]
      field_simp

end Schauder.Analyticity
