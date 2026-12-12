import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM

/-! Real spectral coefficients and their complexification for the interior estimate. -/

namespace Schauder

noncomputable section

/-- Real normalized coefficients in a countable orthonormal angular basis. -/
abbrev RealAngularModes := lp (fun _ : ℕ => ℝ) 2

/-- Taking the real part of each angular coefficient. -/
def angularRealPart : lp (fun _ : ℕ => ℂ) 2 →L[ℝ] RealAngularModes :=
  lp.ampliation ℕ 2 Complex.reCLM

@[simp]
theorem angularRealPart_apply (z : lp (fun _ : ℕ => ℂ) 2) (i : ℕ) :
    angularRealPart z i = (z i).re :=
  lp.ampliation_apply_apply Complex.reCLM z i

theorem norm_angularRealPart_apply_le (z : lp (fun _ : ℕ => ℂ) 2) :
    ‖angularRealPart z‖ ≤ ‖z‖ :=
  lp.norm_mono two_ne_zero fun i => by
    rw [angularRealPart_apply, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (z i)

/-- Complexifying real coefficients preserves their full Hilbert norm. -/
def realAngularToComplex : RealAngularModes →ₗᵢ[ℝ] lp (fun _ : ℕ => ℂ) 2 where
  toLinearMap := (lp.ampliation ℕ 2 Complex.ofRealCLM).toLinearMap
  norm_map' z := by
    change ‖lp.ampliation ℕ 2 Complex.ofRealCLM z‖ = ‖z‖
    have h (i : ℕ) : ‖lp.ampliation ℕ 2 Complex.ofRealCLM z i‖ = ‖z i‖ := by
      rw [lp.ampliation_apply_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    exact le_antisymm (lp.norm_mono two_ne_zero fun i => (h i).le)
      (lp.norm_mono two_ne_zero fun i => (h i).ge)

@[simp]
theorem realAngularToComplex_apply (z : RealAngularModes) (i : ℕ) :
    realAngularToComplex z i = (z i : ℂ) :=
  lp.ampliation_apply_apply Complex.ofRealCLM z i

@[simp]
theorem angularRealPart_realAngularToComplex (z : RealAngularModes) :
    angularRealPart (realAngularToComplex z) = z := by
  apply lp.ext
  funext i
  rw [angularRealPart_apply, realAngularToComplex_apply, Complex.ofReal_re]

/-- Complexification preserves the graph of any real diagonal weight. -/
theorem realAngularToComplex_graph_iff (w : ℕ → ℝ) {u v : RealAngularModes} :
    (∀ i, realAngularToComplex v i = (w i : ℂ) * realAngularToComplex u i) ↔
      ∀ i, v i = w i * u i := by
  simp only [realAngularToComplex_apply, ← Complex.ofReal_mul, Complex.ofReal_inj]

/-- Real parts of coefficients in a real diagonal graph stay in that graph. -/
theorem angularRealPart_graph (w : ℕ → ℝ) {u v : lp (fun _ : ℕ => ℂ) 2}
    (h : ∀ i, v i = (w i : ℂ) * u i) (i : ℕ) :
    angularRealPart v i = w i * angularRealPart u i := by
  simp only [angularRealPart_apply, h i, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end

end Schauder
