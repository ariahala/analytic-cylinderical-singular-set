module

public import Schauder.Estimates.Exceptional.ExceptionalEulerVolterra

/-! The real Euler contraction applies to complex-valued tangential localizations. -/

public section

namespace Schauder

/-- Apply the Euler contraction to real and imaginary parts together. The bound for the
whole complex slice gives a bound for the force in both real components. -/
theorem exceptionalEuler_complex_eq_zero_of_slice_bound {X : Type*} {k c L : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hL : 0 ≤ L) {u v f : ℝ → X → ℂ}
    (hu : ∀ t x, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv : ∀ t x, HasDerivAt (fun s ↦ v s x)
      ((-c) • u t x - k • v t x + f t x) t)
    (hf : ∀ x, Continuous (fun t ↦ f t x))
    (hstrip : ∀ T, ∃ B ≥ 0, ∀ t ≤ T, ∀ x, ‖(u t x, v t x)‖ ≤ B)
    (hforce : ∀ t M, 0 ≤ M → (∀ x, ‖u t x‖ ≤ M) →
      ∀ x, ‖f t x‖ ≤ L * Real.exp (2 * t) * M) :
    ∀ t x, u t x = 0 := by
  let P : Bool → ℂ →L[ℝ] ℝ
    | false => Complex.reCLM
    | true => Complex.imCLM
  let U (t : ℝ) (x : X × Bool) : ℝ := P x.2 (u t x.1)
  let V (t : ℝ) (x : X × Bool) : ℝ := P x.2 (v t x.1)
  let F (t : ℝ) (x : X × Bool) : ℝ := P x.2 (f t x.1)
  have hP (b : Bool) (z : ℂ) : ‖P b z‖ ≤ ‖z‖ := by
    cases b
    · simpa only [P, Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
    · simpa only [P, Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hU (t : ℝ) (x : X × Bool) : HasDerivAt (fun s ↦ U s x) (V t x) t :=
    (P x.2).hasFDerivAt.comp_hasDerivAt t (hu t x.1)
  have hV (t : ℝ) (x : X × Bool) : HasDerivAt (fun s ↦ V s x)
      (-c * U t x - k * V t x + F t x) t := by
    simpa only [U, V, F, Function.comp_def, map_add, map_sub, map_smul, smul_eq_mul] using
      (P x.2).hasFDerivAt.comp_hasDerivAt t (hv t x.1)
  have hF (x : X × Bool) : Continuous (fun t ↦ F t x) :=
    (P x.2).continuous.comp (hf x.1)
  have hB (T : ℝ) : ∃ B ≥ 0, ∀ t ≤ T, ∀ x, ‖(U t x, V t x)‖ ≤ B := by
    obtain ⟨B, hB, hBd⟩ := hstrip T
    refine ⟨B, hB, fun t ht x ↦ ?_⟩
    simpa only [Prod.norm_def, max_le_iff] using
      And.intro ((hP x.2 (u t x.1)).trans ((norm_fst_le _).trans (hBd t ht x.1)))
        ((hP x.2 (v t x.1)).trans ((norm_snd_le _).trans (hBd t ht x.1)))
  have hforce' (t M : ℝ) (hM : 0 ≤ M) (h : ∀ x, ‖U t x‖ ≤ M) (x : X × Bool) :
      ‖F t x‖ ≤ (2 * L) * Real.exp (2 * t) * M := by
    have hb (y : X) : ‖u t y‖ ≤ 2 * M :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by simpa only [two_mul, U, P, Complex.reCLM_apply, Complex.imCLM_apply, ← Real.norm_eq_abs] using add_le_add (h (y, false)) (h (y, true)))
    calc
      _ ≤ L * Real.exp (2 * t) * (2 * M) :=
        (hP x.2 _).trans (hforce t (2 * M) (by positivity) hb x.1)
      _ = _ := by ring
  have hz := exceptionalEuler_eq_zero_of_slice_bound hk hc (show 0 ≤ 2 * L by positivity)
    hU hV hF hB hforce'
  intro t x
  apply Complex.ext
  · simpa only [U, P, Complex.reCLM_apply, Complex.zero_re] using hz t (x, false)
  · simpa only [U, P, Complex.imCLM_apply, Complex.zero_im] using hz t (x, true)

end Schauder
