import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChart
import Schauder.Analysis.Calculus.SecondFDerivLinearPullback
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_flatChart_laplacian :
∀ {n : ℕ} (φ : Vec (1 + n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (X : Vec (1 + n)),
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      translationOp 1 (φ ∘ A.symm) (A X) := by
  intro n φ hφ X L P A
  let ψ : Point n → ℝ := φ ∘ A.symm
  have hφ_eq : φ = ψ ∘ A.toContinuousLinearMap := by
    funext x
    change φ x = φ (A.symm (A x))
    rw [A.symm_apply_apply]
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞
      (φ ∘ (A.symm.toContinuousLinearMap : Point n → Vec (1 + n)))
    exact hφ.comp A.symm.toContinuousLinearMap.contDiff
  have hψ₂ : ContDiff ℝ 2 ψ :=
    hψ.of_le (by first | decide | exact le_top | simp)
  have hψAt : ContDiffAt ℝ 2 ψ (A X) := hψ₂.contDiffAt

  let e (i : Fin (1 + n)) : Vec (1 + n) := EuclideanSpace.single i 1
  let D := fderiv ℝ (fderiv ℝ ψ) (A X)
  have hTransport (v : Vec (1 + n)) :
      fderiv ℝ (fderiv ℝ φ) X v v = D (A v) (A v) := by
    calc
      _ = fderiv ℝ (fderiv ℝ (ψ ∘ A.toContinuousLinearMap)) X v v := by
        rw [hφ_eq]
      _ = _ :=
        fderiv_fderiv_comp_clm_apply_of_contDiffAt A.toContinuousLinearMap ψ X v v hψAt

  obtain ⟨_, _, _, _, hRad, hTan⟩ := degree_one_flatChart_properties n
  change A (e (Fin.castAdd n (0 : Fin 1))) = radialDir n at hRad
  change (∀ i : Fin n, A (e (Fin.natAdd 1 i)) = tangentDir i) at hTan
  calc
    (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X (e i) (e i)) =
        ∑ i : Fin (1 + n), D (A (e i)) (A (e i)) :=
      Finset.sum_congr rfl (fun i _ => hTransport (e i))
    _ = D (radialDir n) (radialDir n) + ∑ i : Fin n, D (tangentDir i) (tangentDir i) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [hRad, hTan]
    _ = translationOp 1 ψ (A X) := by
      simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero,
        dirDeriv_dirDeriv_eq_secondFDeriv hψAt, D]

end Schauder
