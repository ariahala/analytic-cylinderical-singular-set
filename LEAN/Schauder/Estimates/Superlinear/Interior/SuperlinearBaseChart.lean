import Schauder.Analysis.Calculus.SecondFDerivLinearPullback
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian
import Schauder.SuperlinearEstimate
import Schauder.Estimates.Superlinear.Spine.SuperlinearTentCalculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The Hilbert product chart for the normalized spine equation. -/

namespace Schauder

open Set TauCeti
open scoped ContDiff InnerProductSpace Laplacian RealInnerProductSpace

noncomputable section

/-- The cylinder coordinates equipped with the Euclidean product norm. -/
abbrev SpineBase (n : ℕ) := WithLp 2 (Point n)

/-- The same coordinates, with the original norm used in the statements. -/
def spineBaseChart (n : ℕ) : SpineBase n ≃L[ℝ] Point n :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vec n)

def spineBaseBasis (n : ℕ) : OrthonormalBasis (Unit ⊕ Fin n) ℝ (SpineBase n) :=
  (OrthonormalBasis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin n) ℝ)

def spineBaseRadial (n : ℕ) : SpineBase n := spineBaseBasis n (.inl ())

@[simp]
theorem spineBaseChart_basis_radial (n : ℕ) :
    spineBaseChart n (spineBaseRadial n) = radialDir n := by
  simp [spineBaseChart, spineBaseRadial, spineBaseBasis, radialDir]

@[simp]
theorem spineBaseChart_basis_tangent {n : ℕ} (i : Fin n) :
    spineBaseChart n (spineBaseBasis n (.inr i)) = tangentDir i := by
  simp [spineBaseChart, spineBaseBasis, tangentDir, EuclideanSpace.basisFun_apply]

@[simp]
theorem norm_spineBaseRadial (n : ℕ) : ‖spineBaseRadial n‖ = 1 :=
  (spineBaseBasis n).orthonormal.norm_eq_one (.inl ())

@[simp]
theorem superlinearRadius_spineBase {n : ℕ} (x : SpineBase n) :
    superlinearRadius (spineBaseRadial n) x = (spineBaseChart n x).1 := by
  change ⟪spineBaseRadial n, x⟫_ℝ = (spineBaseChart n x).1
  rw [WithLp.prod_inner_apply]
  change ⟪(spineBaseChart n (spineBaseRadial n)).1, (spineBaseChart n x).1⟫_ℝ +
    ⟪(spineBaseChart n (spineBaseRadial n)).2, (spineBaseChart n x).2⟫_ℝ = _
  simp [radialDir, Real.inner_apply]

@[simp]
theorem norm_spineBase_tangent {n : ℕ} (x : SpineBase n) :
    ‖x - superlinearRadius (spineBaseRadial n) x • spineBaseRadial n‖ = ‖(spineBaseChart n x).2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change ‖(spineBaseChart n (x - superlinearRadius (spineBaseRadial n) x • spineBaseRadial n)).1‖ ^ 2 +
    ‖(spineBaseChart n (x - superlinearRadius (spineBaseRadial n) x • spineBaseRadial n)).2‖ ^ 2 = _
  simp only [map_sub, map_smul, superlinearRadius_spineBase, spineBaseChart_basis_radial, radialDir,
    Prod.fst_sub, Prod.snd_sub]
  let a := (spineBaseChart n x).1
  let y := (spineBaseChart n x).2
  change ‖a - a * 1‖ ^ 2 + ‖y - a • (0 : Vec n)‖ ^ 2 = ‖y‖ ^ 2
  simp

/-- The Hilbert and joint coordinate distances are uniformly comparable. -/
theorem spineBase_dist_le_jointDist {n : ℕ} (x y : SpineBase n) :
    dist x y ≤ jointDist (spineBaseChart n x) (spineBaseChart n y) := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2, jointDist, ← Real.norm_eq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  have h₁ : (x - y).fst = (spineBaseChart n x).1 - (spineBaseChart n y).1 := rfl
  have h₂ : (x - y).snd = (spineBaseChart n x).2 - (spineBaseChart n y).2 := rfl
  rw [h₁, h₂]
  nlinarith only [mul_nonneg
    (norm_nonneg ((spineBaseChart n x).1 - (spineBaseChart n y).1))
    (norm_nonneg ((spineBaseChart n x).2 - (spineBaseChart n y).2))]

theorem jointDist_spineBase_le {n : ℕ} (x y : SpineBase n) :
    jointDist (spineBaseChart n x) (spineBaseChart n y) ≤ 2 * dist x y := by
  rw [jointDist, ← Real.norm_eq_abs, dist_eq_norm, two_mul]
  exact add_le_add (WithLp.norm_fst_le ℝ (x - y)) (WithLp.norm_snd_le ℝ (x - y))

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized base operator from the statement is the Hilbert Laplacian
with its radial coefficient and radial drift in the orthonormal product chart. -/
theorem normalizedSuperlinearBase_spineBaseChart (k : ℕ) (q : Point n → E)
    (x : SpineBase n) (hq : ContDiffAt ℝ 2 q (spineBaseChart n x)) :
    let u := q ∘ spineBaseChart n
    let r := superlinearRadius (spineBaseRadial n) x
    r ^ 2 • Δ u x +
        fderiv ℝ u x ((((k : ℝ) + 1) * r) • spineBaseRadial n) =
      normalizedSuperlinearBase k q (spineBaseChart n x) := by
  intro u r
  let A := (spineBaseChart n).toContinuousLinearMap
  let b := spineBaseBasis n
  have hu : ContDiffAt ℝ 2 u x := hq.comp x A.contDiff.contDiffAt
  have huD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD (v w : SpineBase n) :
      fderiv ℝ (fun y => fderiv ℝ u y w) x v =
        dirDeriv (A v) (dirDeriv (A w) q) (A x) := by
    have hEval : fderiv ℝ (fun y => fderiv ℝ u y w) x v = fderiv ℝ (fderiv ℝ u) x v w := by
      let L := ContinuousLinearMap.apply ℝ E w
      have h := L.hasFDerivAt.comp x huD.hasFDerivAt
      exact congrArg (fun T : SpineBase n →L[ℝ] E => T v) h.fderiv
    refine hEval.trans ?_
    exact (fderiv_fderiv_comp_clm_apply_of_contDiffAt A q x v w hq).trans
      (dirDeriv_dirDeriv_eq_secondFDeriv hq (A v) (A w)).symm
  have hFirst :
      fderiv ℝ u x = (fderiv ℝ q (A x)).comp A :=
    (hq.differentiableAt (by norm_num)).hasFDerivAt.comp x A.hasFDerivAt |>.fderiv
  have hRad : A (b (.inl ())) = radialDir n := spineBaseChart_basis_radial n
  have hTan (i : Fin n) : A (b (.inr i)) = tangentDir i := spineBaseChart_basis_tangent i
  have hLap : Δ u x =
      dirDeriv (radialDir n) (dirDeriv (radialDir n) q) (A x) +
        ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) q) (A x) := by
    rw [laplacian_eq_sum_fderiv_fderiv_apply b huD, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [hD, hRad, hTan]
  have hDrift : fderiv ℝ u x ((((k : ℝ) + 1) * r) • spineBaseRadial n) =
      (((k : ℝ) + 1) * r) • dirDeriv (radialDir n) q (A x) := by
    change fderiv ℝ u x ((((k : ℝ) + 1) * r) • b (.inl ())) = _
    rw [hFirst, ContinuousLinearMap.comp_apply, map_smul, hRad, map_smul]
    rfl
  rw [hLap, hDrift, show r = (A x).1 from superlinearRadius_spineBase x]
  rfl

end

end Schauder
