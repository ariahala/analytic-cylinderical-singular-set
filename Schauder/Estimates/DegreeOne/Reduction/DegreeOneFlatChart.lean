import Schauder.PDE.Radial.Coordinates.FlatCartesianChart
import Schauder.PDE.Radial.Coordinates.FlatCartesianMetric

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_flatChart_properties :
∀ (n : ℕ),
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    MeasurePreserving A ∧
      (∀ X, A X = ((L X).1 0, (L X).2)) ∧
      (∀ X, |(A X).1| = ‖(L X).1‖) ∧
      MapsTo A (Metric.ball 0 1) (doubledUnit n) ∧
      A (EuclideanSpace.single (Fin.castAdd n (0 : Fin 1)) 1) = radialDir n ∧
      (∀ i : Fin n, A (EuclideanSpace.single (Fin.natAdd 1 i) 1) = tangentDir i) := by
  intro n L P A
  have hP (v : Vec 1) : P v = v 0 := by
    change v (default : Fin 1) = v 0
    exact congrArg (fun i : Fin 1 => v i) (Subsingleton.elim _ _)
  have hNorm (v : Vec 1) : ‖v‖ = |v 0| := by
    calc
      ‖v‖ = |v (default : Fin 1)| := by
        rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      _ = |v 0| :=
        congrArg (fun i : Fin 1 => |v i|) (Subsingleton.elim _ _)
  let I : Vec 1 ≃ₗᵢ[ℝ] ℝ :=
    { toLinearEquiv := P.toLinearEquiv
      norm_map' := fun v => by
        change ‖P v‖ = ‖v‖
        rw [hP, Real.norm_eq_abs, hNorm] }
  have hPvol : MeasurePreserving P := I.measurePreserving
  have hA (X : Vec (1 + n)) : A X = ((L X).1 0, (L X).2) := by
    change (P (L X).1, (L X).2) = _
    rw [hP]
  refine ⟨?_, hA, ?_, ?_, ?_, ?_⟩
  · have hProd : MeasurePreserving (Prod.map (P : Vec 1 → ℝ) (id : Vec n → Vec n)) :=
      hPvol.prod (MeasurePreserving.id volume)
    exact hProd.comp (finAddEquivProd_volume_and_norm 1 n).1
  · intro X
    rw [hA]
    exact (hNorm (L X).1).symm
  · intro X hX
    have hBlocks : L X ∈ Metric.ball 0 1 ×ˢ Metric.ball 0 1 :=
      mapsTo_finAddEquivProd_ball 1 n 1 hX
    have hRad : ‖(L X).1‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hBlocks.1
    rw [hNorm] at hRad
    change A X ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1
    rw [hA]
    exact ⟨abs_lt.mp hRad, hBlocks.2⟩
  · have hRad :
        L (EuclideanSpace.single (Fin.castAdd n (0 : Fin 1)) 1) =
          (EuclideanSpace.single (0 : Fin 1) 1, 0) :=
      finAddEquivProd_single_castAdd (k := 1) (n := n) 0 1
    rw [hA, hRad]
    simp [radialDir, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  · intro i
    have hTan :
        L (EuclideanSpace.single (Fin.natAdd 1 i) 1) =
          (0, EuclideanSpace.single i 1) :=
      finAddEquivProd_single_natAdd (k := 1) (n := n) i 1
    rw [hA, hTan]
    simp [tangentDir]

end Schauder
