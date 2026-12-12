import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralInterior
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescale

/-! The powers of the center radius in the weighted jet coefficients. -/

namespace Schauder

open scoped ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The number of base derivatives determines the power of the radial weight. -/
def SuperlinearResolventTerm.baseOrder : SuperlinearResolventTerm V → ℕ
  | .value | .angular => 0
  | .deriv _ | .angularDeriv _ => 1
  | .second _ _ => 2

/-- Coefficients of the spectral arrays with their original radial weights. -/
def superlinearWeightedSpectralTerm (term : SuperlinearResolventTerm V) (eigen : ℕ → ℝ)
    (e : V) (q : V → CountableAngularModes) (y : V) (i : ℕ) : ℂ :=
  ((superlinearRadius e y ^ term.baseOrder : ℝ) : ℂ) *
    superlinearSpectralTerm term eigen q y i

/-- Scaling the base by the center radius replaces each original radial
weight by the corresponding power of the scaled radial coordinate. -/
theorem superlinearWeightedSpectralTerm_rescale
    (term : SuperlinearResolventTerm V) (eigen : ℕ → ℝ) {e p x : V} {ρ : ℝ}
    {q : V → CountableAngularModes} (hρ : ρ ≠ 0)
    (hq : ContDiffAt ℝ 2 q (p + ρ • x)) (i : ℕ) :
    let y := p + ρ • x
    let u := fun z => q (p + ρ • z)
    superlinearWeightedSpectralTerm term eigen e q y i =
      ((((superlinearRadius e y / ρ) ^ term.baseOrder : ℝ)) : ℂ) *
        superlinearSpectralTerm term eigen u x i := by
  dsimp only
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hd := hq.differentiableAt (by norm_num)
  cases term with
  | value =>
    simp [superlinearWeightedSpectralTerm, superlinearSpectralTerm, SuperlinearResolventTerm.baseOrder]
  | angular =>
    simp [superlinearWeightedSpectralTerm, superlinearSpectralTerm, SuperlinearResolventTerm.baseOrder]
  | deriv v =>
    simp only [superlinearWeightedSpectralTerm, superlinearSpectralTerm, SuperlinearResolventTerm.baseOrder,
      pow_one, fderiv_spine_rescale_apply hd, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_div]
    field_simp [hρC]
  | angularDeriv v =>
    simp only [superlinearWeightedSpectralTerm, superlinearSpectralTerm, SuperlinearResolventTerm.baseOrder,
      pow_one, fderiv_spine_rescale_apply hd, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_div]
    field_simp [hρC]
  | second v w =>
    simp only [superlinearWeightedSpectralTerm, superlinearSpectralTerm, SuperlinearResolventTerm.baseOrder,
      fderiv_fderiv_spine_rescale_apply hq, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_pow, Complex.ofReal_div]
    field_simp [hρC]

end

end Schauder
