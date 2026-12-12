import Schauder.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Schauder

open MeasureTheory
open scoped ENNReal

private noncomputable def cartesianL2Chart (k n : ℕ) :
    Vec (k + n) ≃ₗᵢ[ℝ] WithLp 2 (Vec k × Vec n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

/-- Splitting the flat Euclidean coordinates into radial and tangential blocks
preserves Lebesgue measure and splits the square of the Euclidean norm. -/
theorem finAddEquivProd_volume_and_norm (k n : ℕ) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    MeasurePreserving L ∧
      ∀ x, ‖x‖ ^ 2 = ‖(L x).1‖ ^ 2 + ‖(L x).2‖ ^ 2 := by
  intro L
  have hL (x : Vec (k + n)) : L x = WithLp.ofLp (cartesianL2Chart k n x) := rfl
  refine ⟨?_, fun x => ?_⟩
  · change MeasurePreserving (WithLp.ofLp ∘ cartesianL2Chart k n)
    exact (WithLp.volume_preserving_ofLp (Vec k) (Vec n)).comp
      (cartesianL2Chart k n).measurePreserving
  · rw [hL, ← (cartesianL2Chart k n).norm_map x]
    exact WithLp.prod_norm_sq_eq_of_L2 (cartesianL2Chart k n x)

/-- A radial coordinate basis vector has zero tangential block. -/
theorem finAddEquivProd_single_castAdd {k n : ℕ} (i : Fin k) (r : ℝ) :
    (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
      (EuclideanSpace.single (Fin.castAdd n i) r) = (EuclideanSpace.single i r, 0) := by
  change WithLp.ofLp (cartesianL2Chart k n (EuclideanSpace.single (Fin.castAdd n i) r)) = _
  simp only [cartesianL2Chart, LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single,
    finSumFinEquiv_symm_apply_castAdd]
  ext j <;> simp [PiLp.sumPiLpEquivProdLpPiLp, EuclideanSpace.single, PiLp.single_apply,
    Pi.single_apply]

/-- A tangential coordinate basis vector has zero radial block. -/
theorem finAddEquivProd_single_natAdd {k n : ℕ} (j : Fin n) (r : ℝ) :
    (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
      (EuclideanSpace.single (Fin.natAdd k j) r) = (0, EuclideanSpace.single j r) := by
  change WithLp.ofLp (cartesianL2Chart k n (EuclideanSpace.single (Fin.natAdd k j) r)) = _
  simp only [cartesianL2Chart, LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single,
    finSumFinEquiv_symm_apply_natAdd]
  ext i <;> simp [PiLp.sumPiLpEquivProdLpPiLp, EuclideanSpace.single, PiLp.single_apply,
    Pi.single_apply]

end Schauder
