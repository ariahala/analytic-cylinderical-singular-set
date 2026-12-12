import Schauder.SuperlinearEstimate
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! The normalized exceptional equation in logarithmic radius. -/

namespace Schauder

open Set
open scoped Laplacian

private theorem contDiffAt_positive_halfCylinder {n : ℕ} {u : Point n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) (y : Vec n) :
    ContDiffAt ℝ 2 u (r, y) :=
  hu.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hr, mem_univ y⟩)

private theorem dirDeriv_differentiableAt {n : ℕ} {u : Point n → ℝ} {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) (d : Point n) :
    DifferentiableAt ℝ (dirDeriv d u) p := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ d).differentiableAt.comp p hd

/-- The first and second directional derivatives on the tangential slice
are the joint directional derivatives with zero radial component. -/
theorem exceptional_tangential_slice_jets_eq {n : ℕ} {u : Point n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) (y : Vec n) (i : Fin n) :
    let g := fun z : Vec n ↦ u (r, z)
    let d := EuclideanSpace.basisFun (Fin n) ℝ i
    fderiv ℝ g y d = dirDeriv (tangentDir i) u (r, y) ∧
      fderiv ℝ (fun z ↦ fderiv ℝ g z d) y d =
        dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) (r, y) := by
  intro g d
  let L := ContinuousLinearMap.inr ℝ ℝ (Vec n)
  have hA (z : Vec n) : HasFDerivAt (fun w : Vec n ↦ (r, w)) L z := by
    have hEq : ((fun _ : Vec n ↦ (r, (0 : Vec n))) + ⇑L) = fun w ↦ (r, w) := by
      funext w
      simp [L, Pi.add_apply, Prod.mk_add_mk]
    rw [← hEq]
    simpa only [zero_add] using (hasFDerivAt_const (c := (r, (0 : Vec n))) z).add L.hasFDerivAt
  have he : L d = tangentDir i := by
    simp [L, d, tangentDir, EuclideanSpace.basisFun_apply]
  have hfirst : (fun z : Vec n ↦ fderiv ℝ g z d) =
      fun z : Vec n ↦ dirDeriv (tangentDir i) u (r, z) := by
    funext z
    have hdu := (contDiffAt_positive_halfCylinder hu hr z).differentiableAt (by norm_num)
    change fderiv ℝ (u ∘ fun w : Vec n ↦ (r, w)) z d = _
    rw [(hdu.hasFDerivAt.comp z (hA z)).fderiv,
      ContinuousLinearMap.comp_apply, he]
    rfl
  refine ⟨congrFun hfirst y, ?_⟩
  rw [hfirst]
  have hdu := dirDeriv_differentiableAt (contDiffAt_positive_halfCylinder hu hr y) (tangentDir i)
  change fderiv ℝ (dirDeriv (tangentDir i) u ∘ fun w : Vec n ↦ (r, w)) y d = _
  rw [(hdu.hasFDerivAt.comp y (hA y)).fderiv, ContinuousLinearMap.comp_apply, he]
  rfl

/-- On the Euclidean tangential slice, the Laplacian agrees with the
tangential trace in the normalized operator. -/
theorem exceptional_laplacian_slice_eq_sum {n : ℕ} {u : Point n → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) (y : Vec n) :
    Δ (fun z : Vec n ↦ u (r, z)) y =
      ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) (r, y) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hsmooth : ContDiffAt ℝ 2 (fun z : Vec n ↦ u (r, z)) y :=
    (contDiffAt_positive_halfCylinder hu hr y).comp y
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hD := (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hD]
  apply Finset.sum_congr rfl
  intro i _
  exact (exceptional_tangential_slice_jets_eq hu hr y i).2

/-- The logarithmic substitution takes the homogeneous exceptional equation to
the forced scalar Euler equation used after tangential localization. -/
theorem exceptional_logRadius_equation {n k : ℕ} {u : Point n → ℝ} {c : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ))
    (h : ∀ r > 0, ∀ y : Vec n, normalizedSuperlinearBase k u (r, y) + c * u (r, y) = 0)
    (t : ℝ) (y : Vec n) :
    let U := fun s : ℝ ↦ u (Real.exp s, y)
    let V := fun s : ℝ ↦ Real.exp s * dirDeriv (radialDir n) u (Real.exp s, y)
    HasDerivAt U (V t) t ∧
      HasDerivAt V (-c * U t - (k : ℝ) * V t -
        Real.exp (2 * t) * (Δ (fun z : Vec n ↦ u (Real.exp t, z)) y)) t := by
  intro U V
  let e := radialDir n
  have hup := contDiffAt_positive_halfCylinder hu (Real.exp_pos t) y
  have hA : HasDerivAt (fun s : ℝ ↦ (Real.exp s, y)) (Real.exp t • e) t := by
    simpa [e, radialDir] using (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t y)
  have hU := (hup.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hA
  have hUr : HasDerivAt U (V t) t := by
    simpa only [U, V, e, dirDeriv, Function.comp_def, map_smul, smul_eq_mul] using hU
  have hd := (dirDeriv_differentiableAt hup e).hasFDerivAt.comp_hasDerivAt t hA
  have hV := (Real.hasDerivAt_exp t).mul hd
  refine ⟨hUr, hV.congr_deriv ?_⟩
  have heq := h (Real.exp t) (Real.exp_pos t) y
  rw [exceptional_laplacian_slice_eq_sum hu (Real.exp_pos t) y,
    show (2 : ℝ) * t = t + t by ring, Real.exp_add]
  simp only [normalizedSuperlinearBase, smul_eq_mul, dirDeriv] at heq
  simp only [U, V, e, Function.comp_apply, dirDeriv, map_smul, smul_eq_mul]
  linear_combination heq

end Schauder
