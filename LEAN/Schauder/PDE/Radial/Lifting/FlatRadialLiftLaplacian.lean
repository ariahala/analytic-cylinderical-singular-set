import Schauder.PDE.Radial.Coordinates.FlatCartesianChart
import Schauder.PDE.Radial.Lifting.RadialLiftBlockLaplacian
import Schauder.PDE.Radial.Coordinates.FlatPullbackLaplacianSplit

namespace Schauder

open scoped BigOperators

/-- Evaluation of the second Fréchet derivative at two fixed directions
agrees with the iterated directional derivative. -/
theorem dirDeriv_dirDeriv_eq_secondFDeriv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p) (a b : Point n) :
    dirDeriv a (dirDeriv b u) p = fderiv ℝ (fderiv ℝ u) p a b := by
  let L := ContinuousLinearMap.apply ℝ E b
  have h := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  have hcomp := L.hasFDerivAt.comp p h
  exact congrArg (fun T : Point n →L[ℝ] E => T a) hcomp.fderiv

/-- The flat Laplacian of the radial lift agrees with the translation operator
at positive radius. -/
theorem sum_secondFDeriv_flatRadialLift_eq_translationOp_vec {k n d : ℕ}
    (z : Point n → Vec d)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (X : Vec (k + n)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let p : Point n := (‖(L X).1‖, (L X).2)
    let u (x : Vec (k + n)) := z (‖(L x).1‖, (L x).2)
    p ∈ cylinder n 1 →
    (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ u) X (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) = translationOp k z p := by
  intro L p u hp
  let w (y : Vec k × Vec n) := z (‖y.1‖, y.2)
  let e (i : Fin (k + n)) : Vec (k + n) := EuclideanSpace.single i 1
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt : ContDiffAt ℝ 2 z p := hz.contDiffAt (hopen.mem_nhds hp)
  have hr : 0 < ‖(L X).1‖ := hp.1.1
  have hx : (L X).1 ≠ 0 := norm_pos_iff.mp hr
  have hnorm : ContDiffAt ℝ 2 (fun y : Vec k × Vec n => ‖y.1‖) (L X) :=
    (contDiffAt_norm ℝ hx).comp (L X) contDiff_fst.contDiffAt
  have hw : ContDiffAt ℝ 2 w (L X) :=
    hzAt.comp (L X) (hnorm.prodMk contDiff_snd.contDiffAt)
  change (∑ i : Fin (k + n),
    fderiv ℝ (fderiv ℝ (fun q => w (L.toContinuousLinearMap q))) X (e i) (e i)) = _
  rw [sum_secondFDeriv_flat_pullback_split L.toContinuousLinearMap w X e hw]
  have hrad (i : Fin k) :
      L.toContinuousLinearMap (e (Fin.castAdd n i)) = (EuclideanSpace.single i 1, 0) :=
    finAddEquivProd_single_castAdd i 1
  have htan (j : Fin n) :
      L.toContinuousLinearMap (e (Fin.natAdd k j)) = (0, EuclideanSpace.single j 1) :=
    finAddEquivProd_single_natAdd j 1
  simp_rw [hrad, htan]
  have hblock := radialLift_blockLaplacian_vec z (L X).1 (L X).2 hz hp
  change (∑ i : Fin k, fderiv ℝ (fderiv ℝ w) (L X)
      (EuclideanSpace.basisFun (Fin k) ℝ i, 0) (EuclideanSpace.basisFun (Fin k) ℝ i, 0)) +
    (∑ j : Fin n, fderiv ℝ (fderiv ℝ w) (L X)
      (0, EuclideanSpace.basisFun (Fin n) ℝ j) (0, EuclideanSpace.basisFun (Fin n) ℝ j)) =
    fderiv ℝ (fderiv ℝ z) p (1, 0) (1, 0) +
      (((k : ℝ) - 1) / p.1) • fderiv ℝ z p (1, 0) +
      (∑ j : Fin n, fderiv ℝ (fderiv ℝ z) p
        (0, EuclideanSpace.basisFun (Fin n) ℝ j) (0, EuclideanSpace.basisFun (Fin n) ℝ j)) at hblock
  simp only [EuclideanSpace.basisFun_apply] at hblock
  simp only [translationOp, dirDeriv_dirDeriv_eq_secondFDeriv hzAt]
  exact hblock

/-- The translation-mode specialization of the flat radial lift identity. -/
theorem sum_secondFDeriv_flatRadialLift_eq_translationOp {k n m : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (z : Point n → Vec (k + m))
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (X : Vec (k + n)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let p : Point n := (‖(L X).1‖, (L X).2)
    let u (x : Vec (k + n)) := z (‖(L x).1‖, (L x).2)
    p ∈ cylinder n 1 →
    (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ u) X (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)) = translationOp k z p :=
  sum_secondFDeriv_flatRadialLift_eq_translationOp_vec z hz X

end Schauder
