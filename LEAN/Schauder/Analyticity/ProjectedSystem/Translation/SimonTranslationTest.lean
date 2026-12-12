import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEuclideanSupportChart

/-! # Differential of a translation test in physical chart coordinates -/

namespace Schauder.Analyticity

open Set Filter

variable {k l n d : ℕ}

/-- The radial coordinate projection for index zero and the corresponding
axial projection at each successor index. -/
noncomputable def simonBaseCoordinate (n : ℕ) : Fin (n+1) → Point n →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ (Vec n))
    (fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec n)))

/-- A base vector decomposes in the fixed radial and axial coordinate directions. -/
theorem sum_simonBaseCoordinate_smul_coordDir (u : Point n) :
    ∑ j, simonBaseCoordinate n j u • coordDir n j = u := by
  obtain ⟨r,y⟩ := u
  rw [Fin.sum_univ_succ]
  change r • radialDir n + (∑ i : Fin n, y i • tangentDir i) = (r,y)
  apply Prod.ext
  · simp [radialDir, tangentDir, Prod.fst_sum]
  · have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
    simpa [radialDir, tangentDir, Prod.snd_sum, EuclideanSpace.basisFun_apply] using h

/-- Changing one radial or axial column of a chart frame by a constant
transverse translation, expressed in unsplit ambient Euclidean coordinates. -/
noncomputable def simonTranslationFrameVariation (hk : k = l+1) (w : Vec d)
    (j : Fin (n+1)) : Vec (k+n) →L[ℝ] Vec (d+n) :=
  let T : Vec (k+n) ≃L[ℝ] Point n × Vec l := simonEuclideanChartCoords n hk
  let π : Vec (k+n) →L[ℝ] Point n := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  ((simonBaseCoordinate n j).comp π).smulRight ((splitCoords d n).symm (w,0))

/-- The translation test at a chart point uses its physical base coordinate.
Its angular derivative vanishes. -/
noncomputable def simonTranslationTest (hk : k = l+1) (w : Vec d) (φ : Point n → ℝ)
    (z : Vec (k+n)) : Vec (d+n) :=
  φ ((simonEuclideanChartCoords n hk z).1) • (splitCoords d n).symm (w,0)

private theorem smulRight_comp_eq_sum_baseCoordinate
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (π : Y →L[ℝ] Point n) (a : Z) (L : Point n →L[ℝ] ℝ) :
    (L.comp π).smulRight a =
      ∑ j, L (coordDir n j) • ((simonBaseCoordinate n j).comp π).smulRight a := by
  apply ContinuousLinearMap.ext
  intro v
  let u := π v
  have hLu : L u = ∑ j, simonBaseCoordinate n j u * L (coordDir n j) := by
    calc L u = L (∑ j, simonBaseCoordinate n j u • coordDir n j) :=
            congrArg L (sum_simonBaseCoordinate_smul_coordDir u).symm
         _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  change (L u) • a = _
  rw [hLu, Finset.sum_smul]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· • a) (mul_comm _ _)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 70000 in
set_option cleanup.letToHave false in
/-- Its spatial frame derivative splits into the independent radial and axial
test derivatives and the corresponding constant translation frame variations. -/
theorem fderiv_simonTranslationTest (hk : k = l+1) (w : Vec d) (φ : Point n → ℝ)
    (z : Vec (k+n)) (hφ : DifferentiableAt ℝ φ (simonEuclideanChartCoords n hk z).1) :
    fderiv ℝ (simonTranslationTest (n := n) hk w φ) z =
      ∑ j : Fin (n+1), dirDeriv (coordDir n j) φ (simonEuclideanChartCoords n hk z).1 •
        simonTranslationFrameVariation (n := n) hk w j := by
  let T : Vec (k+n) ≃L[ℝ] Point n × Vec l := simonEuclideanChartCoords n hk
  let π : Vec (k+n) →L[ℝ] Point n := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let a : Vec (d+n) := (splitCoords d n).symm (w,0)
  have hD : HasFDerivAt (simonTranslationTest (n := n) hk w φ)
      (((fderiv ℝ φ (π z)).comp π).smulRight a) z :=
    (hφ.hasFDerivAt.comp z π.hasFDerivAt).smul_const a
  exact hD.fderiv.trans (smulRight_comp_eq_sum_baseCoordinate π a (fderiv ℝ φ (π z)))

set_option cleanup.letToHave false in
/-- A localized coordinate test has exactly the selected frame variation
wherever it agrees with the base coordinate on a neighborhood. -/
theorem fderiv_simonTranslationTest_eq_frameVariation (hk : k = l+1) (w : Vec d) (φ : Point n → ℝ)
    (j : Fin (n+1)) (z : Vec (k+n))
    (hloc : φ =ᶠ[nhds (simonEuclideanChartCoords n hk z).1] simonBaseCoordinate n j) :
    fderiv ℝ (simonTranslationTest (n := n) hk w φ) z =
      simonTranslationFrameVariation (n := n) hk w j := by
  let T := simonEuclideanChartCoords n hk
  let π : Vec (k+n) →L[ℝ] Point n :=
    (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  have hL : HasFDerivAt φ (simonBaseCoordinate n j) (π z) :=
    (simonBaseCoordinate n j).hasFDerivAt.congr_of_eventuallyEq hloc
  exact ((hL.comp z π.hasFDerivAt).smul_const ((splitCoords d n).symm (w,0))).fderiv

end Schauder.Analyticity
