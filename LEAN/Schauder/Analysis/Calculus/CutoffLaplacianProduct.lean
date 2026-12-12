import Schauder.PDE.Heat.Kernel.HeatEquationByDilation

namespace Schauder

open scoped BigOperators

/-- The coordinate Laplacian of a product has two pure second-derivative terms
and twice the sum of the products of the first coordinate derivatives. -/
theorem sum_secondFDeriv_mul_apply_eq_cutoff {N : ℕ} (χ φ : Vec N → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (x : Vec N) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    (∑ i : Fin N, fderiv ℝ (fderiv ℝ (fun y => χ y * φ y)) x (e i) (e i)) =
      χ x * (∑ i : Fin N, fderiv ℝ (fderiv ℝ φ) x (e i) (e i)) +
        2 * (∑ i : Fin N, fderiv ℝ χ x (e i) * fderiv ℝ φ x (e i)) +
        φ x * (∑ i : Fin N, fderiv ℝ (fderiv ℝ χ) x (e i) (e i)) := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let D (u : Vec N → ℝ) (i : Fin N) (y : Vec N) : ℝ := fderiv ℝ u y (e i)
  let D₂ (u : Vec N → ℝ) (i : Fin N) : ℝ := fderiv ℝ (fderiv ℝ u) x (e i) (e i)
  change (∑ i : Fin N, D₂ (fun y => χ y * φ y) i) =
    χ x * (∑ i : Fin N, D₂ φ i) +
      2 * (∑ i : Fin N, D χ i x * D φ i x) +
      φ x * (∑ i : Fin N, D₂ χ i)

  have hgrad (u : Vec N → ℝ) (hu : ContDiff ℝ 2 u) :
      ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by norm_num)
  have h_eval (u : Vec N → ℝ) (hu : ContDiff ℝ 2 u) (i : Fin N) (v : Vec N) :
      fderiv ℝ (D u i) x v = fderiv ℝ (fderiv ℝ u) x v (e i) := by
    have hc : HasFDerivAt (fun _ : Vec N => e i) (0 : Vec N →L[ℝ] Vec N) x := by
      apply hasFDerivAt_const
    have h := (((hgrad u hu).differentiable one_ne_zero x).hasFDerivAt).clm_apply hc
    change fderiv ℝ (fun y : Vec N => fderiv ℝ u y (e i)) x v = _
    simp [h.fderiv]
  have hD (u : Vec N → ℝ) (hu : ContDiff ℝ 2 u) (i : Fin N) :
      DifferentiableAt ℝ (D u i) x := by
    have hd : ContDiff ℝ 1 (D u i) := (hgrad u hu).clm_apply contDiff_const
    exact hd.differentiable one_ne_zero x

  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  -- Keep the first product rule as a function equality so it rewrites under `fderiv`.
  have h_first (i : Fin N) :
      D (fun y => χ y * φ y) i =
        fun y => χ y * D φ i y + φ y * D χ i y := by
    funext y
    have h := (hχdiff y).hasFDerivAt.mul (hφdiff y).hasFDerivAt
    change HasFDerivAt (fun z => χ z * φ z) _ y at h
    change fderiv ℝ (fun z => χ z * φ z) y (e i) =
      χ y * fderiv ℝ φ y (e i) + φ y * fderiv ℝ χ y (e i)
    rw [h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]

  have h_second (i : Fin N) :
      D₂ (fun y => χ y * φ y) i =
        χ x * D₂ φ i + 2 * (D χ i x * D φ i x) + φ x * D₂ χ i := by
    have h := ((hχdiff x).hasFDerivAt.mul (hD φ hφ i).hasFDerivAt).add
      ((hφdiff x).hasFDerivAt.mul (hD χ hχ i).hasFDerivAt)
    change HasFDerivAt (fun y => χ y * D φ i y + φ y * D χ i y) _ x at h
    change fderiv ℝ (fderiv ℝ (fun y => χ y * φ y)) x (e i) (e i) = _
    rw [← h_eval (fun y => χ y * φ y) (hχ.mul hφ) i (e i), h_first i, h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, h_eval χ hχ i (e i), h_eval φ hφ i (e i)]
    dsimp only [D, D₂]
    ring

  simp only [h_second, Finset.sum_add_distrib, Finset.mul_sum]

end Schauder
