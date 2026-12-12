import Schauder.Estimates.Superlinear.Interior.SuperlinearFrozenOperator
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralLimit

/-!
# The projected interior equation and its angular coefficients
-/

namespace Schauder

open scoped Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Projection of a value in the domain of the angular operator commutes with that operator.
The graph equation records the full image in the countable Hilbert space. -/
theorem angularScale_angularTruncate_eq (m : ℕ) (eigen : ℕ → ℝ)
    {z w : lp (fun _ : ℕ => ℂ) 2} (hz : ∀ i, w i = (eigen i : ℂ) * z i) :
    angularScale (fun i : Fin m => eigen i) (angularTruncate m z) = angularTruncate m w := by
  apply PiLp.ext
  intro i
  simp only [angularScale_apply, angularTruncate_apply]
  exact (hz i).symm

/-- The countable angular equation passes to every finite initial-segment projection.
Here `Au` denotes the full angular image of `u`. -/
theorem superlinearEquation_angularTruncate [FiniteDimensional ℝ V] (m : ℕ)
    (eigen : ℕ → ℝ) {u Au g : V → lp (fun _ : ℕ => ℂ) 2} {a b : ℝ} {x : V}
    (v : V) (hu : ContDiffAt ℝ 2 u x)
    (hAu : ∀ i, Au x i = (eigen i : ℂ) * u x i)
    (heq : Δ u x + b • fderiv ℝ u x v - a • Au x = g x) :
    Δ (angularTruncate m ∘ u) x + b • fderiv ℝ (angularTruncate m ∘ u) x v -
      a • angularScale (fun i : Fin m => eigen i) (angularTruncate m (u x)) =
      angularTruncate m (g x) := by
  rw [laplacian_angularTruncate m hu,
    fderiv_angularTruncate_apply m (hu.differentiableAt (by norm_num)) v,
    angularScale_angularTruncate_eq m eigen hAu, ← heq]
  simp only [map_sub, map_add, ContinuousLinearMap.map_smul_of_tower]

/-- Each component of the estimated tuple on a truncation is exactly the corresponding
initial segment of the full spectral coefficients. This description also applies to
the angularly weighted derivative before it is known to take values in the full space. -/
theorem superlinearFrozenTerm_angularTruncate_apply (m : ℕ) (eigen : ℕ → ℝ)
    (term : SuperlinearResolventTerm V) {u : V → lp (fun _ : ℕ => ℂ) 2} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    superlinearFrozenTerm term (fun j : Fin m => eigen j) (angularTruncate m ∘ u) x i =
      match term with
      | .value => u x i
      | .deriv v => fderiv ℝ u x v i
      | .angular => (eigen i : ℂ) * u x i
      | .second v w => fderiv ℝ (fun y => fderiv ℝ u y w) x v i
      | .angularDeriv v => (√(eigen i) : ℂ) * fderiv ℝ u x v i := by
  have hd := hu.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  cases term with
  | value => rfl
  | deriv v =>
    simp only [superlinearFrozenTerm, fderiv_angularTruncate_apply m hd, angularTruncate_apply]
  | angular =>
    simp only [superlinearFrozenTerm, Function.comp_apply, angularScale_apply, angularTruncate_apply]
  | second v w =>
    simp only [superlinearFrozenTerm, fderiv_fderiv_angularTruncate_apply m hu,
      angularTruncate_apply]
  | angularDeriv v =>
    simp only [superlinearFrozenTerm, angularScale_apply, fderiv_angularTruncate_apply m hd,
      angularTruncate_apply]

end Schauder
