import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian
import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.PDE.Radial.Coordinates.RadialLineNormDerivatives

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

set_option maxHeartbeats 1000000 in
theorem sum_secondFDeriv_degreeOneHeight :
∀ {k n d : ℕ} (i : Fin k) (z : Point n → Vec d)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (X : Vec (k + n)),
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let p : Point n := (‖(L X).1‖, (L X).2)
    let W (x : Vec (k + n)) : Vec d := (L x).1 i • z (‖(L x).1‖, (L x).2)
    p ∈ cylinder n 1 →
    (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ W) X
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) =
      (L X).1 i • degreeOneOp k z p := by
  intro k n d i z hz X L p W hp
  let u (x : Vec (k + n)) : Vec d := z (‖(L x).1‖, (L x).2)
  let e (j : Fin (k + n)) : Vec (k + n) := EuclideanSpace.single j 1
  let ℓ : Vec (k + n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp L.toContinuousLinearMap)
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt : ContDiffAt ℝ 2 z p := hz.contDiffAt (hopen.mem_nhds hp)
  have hr : 0 < ‖(L X).1‖ := hp.1.1
  have hx : (L X).1 ≠ 0 := norm_pos_iff.mp hr
  have hfst : ContDiffAt ℝ 2 (fun x : Vec (k + n) => (L x).1) X :=
    contDiff_fst.contDiffAt.comp X L.toContinuousLinearMap.contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ 2 (fun x : Vec (k + n) => (L x).2) X :=
    contDiff_snd.contDiffAt.comp X L.toContinuousLinearMap.contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ 2 (fun x : Vec (k + n) => ‖(L x).1‖) X :=
    (contDiffAt_norm ℝ hx).comp X hfst
  have huAt : ContDiffAt ℝ 2 u X := hzAt.comp X (hnorm.prodMk hsnd)
  have htrace :
      (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ u) X (e j) (e j)) =
        translationOp k z p :=
    sum_secondFDeriv_flatRadialLift_eq_translationOp_vec z hz X hp
  have hrad (j : Fin k) :
      L (e (Fin.castAdd n j)) = (EuclideanSpace.single j 1, 0) :=
    finAddEquivProd_single_castAdd j 1
  have htan (j : Fin n) :
      L (e (Fin.natAdd k j)) = (0, EuclideanSpace.single j 1) :=
    finAddEquivProd_single_natAdd j 1
  have hcoordRad (j : Fin k) :
      ℓ (e (Fin.castAdd n j)) = if j = i then 1 else 0 := by
    change (L (e (Fin.castAdd n j))).1 i = _
    rw [hrad]
    change (EuclideanSpace.single j (1 : ℝ)) i = _
    first
    | simpa [eq_comm]
    | simpa [EuclideanSpace.single_apply, eq_comm]
    | simpa [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    | simpa [EuclideanSpace.single, PiLp.single, Pi.single_apply, eq_comm]
  have hcoordTan (j : Fin n) : ℓ (e (Fin.natAdd k j)) = 0 := by
    change (L (e (Fin.natAdd k j))).1 i = 0
    simp [htan]
  let g (j : Fin (k + n)) : Vec d := ℓ (e j) • fderiv ℝ u X (e j)
  have hsum : (∑ j : Fin (k + n), g j) = fderiv ℝ u X (e (Fin.castAdd n i)) := by
    rw [Fin.sum_univ_add]
    simp only [g, hcoordRad, hcoordTan, zero_smul, Finset.sum_const_zero, add_zero]
    calc
      (∑ j : Fin k, (if j = i then (1 : ℝ) else 0) •
          fderiv ℝ u X (e (Fin.castAdd n j))) =
          ∑ j : Fin k, if j = i then fderiv ℝ u X (e (Fin.castAdd n j)) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : j = i <;> simp [hj]
      _ = _ := by simp

  let v : Vec k := EuclideanSpace.single i 1
  let a : ℝ := (L X).1 i / p.1
  have hinner : ⟪(L X).1, v⟫ = (L X).1 i := by
    have hv : EuclideanSpace.basisFun (Fin k) ℝ i = v := by
      simp only [EuclideanSpace.basisFun_apply, v]
    rw [← hv, EuclideanSpace.inner_basisFun_real]
  have hρ : HasDerivAt (fun t : ℝ => ‖(L X).1 + t • v‖) a 0 := by
    have h := (radialLine_norm_derivatives (L X).1 v hx).1
    change HasDerivAt (fun t : ℝ => ‖(L X).1 + t • v‖)
      (⟪(L X).1, v⟫ / ‖(L X).1‖) 0 at h
    rw [hinner] at h
    exact h
  let q (t : ℝ) : Point n := (‖(L X).1 + t • v‖, (L X).2)
  have hq : HasDerivAt q (a, 0) 0 := hρ.prodMk (hasDerivAt_const 0 (L X).2)
  have hq0 : q 0 = p := by simp only [q, p, zero_smul, add_zero]
  let A (t : ℝ) : Vec (k + n) := X + t • e (Fin.castAdd n i)
  have hA : HasDerivAt A (e (Fin.castAdd n i)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) X).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (e (Fin.castAdd n i)))
    change HasDerivAt A _ 0 at h
    simpa only [id_eq, one_smul, zero_add] using h
  have hA0 : A 0 = X := by simp only [A, zero_smul, add_zero]
  have hcompose : u ∘ A = z ∘ q := by
    funext t
    change z (‖(L (X + t • e (Fin.castAdd n i))).1‖,
      (L (X + t • e (Fin.castAdd n i))).2) = z (q t)
    rw [map_add, map_smul, hrad]
    change z (‖(L X).1 + t • v‖, (L X).2 + t • (0 : Vec n)) = z (q t)
    simp only [q, smul_zero, add_zero]
  have hscale : (a, (0 : Vec n)) = a • radialDir n := by
    change (a, (0 : Vec n)) = a • ((1 : ℝ), (0 : Vec n))
    simp
  have hzD : HasFDerivAt z (fderiv ℝ z p) (q 0) := by
    rw [hq0]
    exact (hzAt.differentiableAt (by decide)).hasFDerivAt
  have huD : HasFDerivAt u (fderiv ℝ u X) (A 0) := by
    rw [hA0]
    exact (huAt.differentiableAt (by decide)).hasFDerivAt
  have hderiv :
      fderiv ℝ u X (e (Fin.castAdd n i)) = a • dirDeriv (radialDir n) z p := by
    have huLine := huD.comp_hasDerivAt 0 hA
    have hzLine := hzD.comp_hasDerivAt 0 hq
    change HasDerivAt (u ∘ A) (fderiv ℝ u X (e (Fin.castAdd n i))) 0 at huLine
    rw [hcompose] at huLine
    rw [hscale, map_smul] at hzLine
    exact huLine.deriv.symm.trans hzLine.deriv

  have hproduct (j : Fin (k + n)) :
      fderiv ℝ (fderiv ℝ W) X (e j) (e j) =
        ℓ X • fderiv ℝ (fderiv ℝ u) X (e j) (e j) + (g j + g j) := by
    have h := coordinateProduct_weighted_hessian ℓ u X (e j) (e j) huAt
    change ℓ X • fderiv ℝ (fderiv ℝ u) X (e j) (e j) =
      fderiv ℝ (fderiv ℝ W) X (e j) (e j) - g j - g j at h
    rw [h]
    abel
  have hop : degreeOneOp k z p =
      translationOp k z p + (2 / p.1) • dirDeriv (radialDir n) z p := by
    unfold degreeOneOp translationOp
    simp only [div_eq_mul_inv, two_mul, add_mul, sub_mul, one_mul, add_smul, sub_smul] <;>
      abel
  have hcoeff : ℓ X * (2 / p.1) = a + a := by
    change (L X).1 i * (2 / p.1) = (L X).1 i / p.1 + (L X).1 i / p.1
    simp only [div_eq_mul_inv]
    ring
  change (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ W) X (e j) (e j)) =
    ℓ X • degreeOneOp k z p
  simp_rw [hproduct]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, htrace, Finset.sum_add_distrib,
    hsum, hderiv, hop, smul_add, smul_smul, hcoeff, add_smul]

end Schauder
