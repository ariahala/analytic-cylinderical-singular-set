import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeInverseBound
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessGaugeRegularImage

/-! # Inverting the horizontal coordinates of a normalized slice chart -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set
open scoped ContDiff NNReal

noncomputable section

private theorem exists_contDiff_rightInverse_on_ball_of_fderiv_sub_id_le_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (Q : E → E) (x₀ : E) {R : ℝ} (hR : 0 < R)
    (hQ : ContDiffOn ℝ ∞ Q (ball x₀ R))
    (hCenter : dist (Q x₀) x₀ ≤ R / 8)
    (hDerivative : ∀ x ∈ ball x₀ R, ‖fderiv ℝ Q x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ G : E → E, ContDiffOn ℝ ∞ G (ball x₀ (R / 8)) ∧ ∀ y ∈ ball x₀ (R / 8),
      G y ∈ ball x₀ R ∧ Q (G y) = y ∧ ∀ x ∈ ball x₀ R, Q x = y → x = G y := by
  let F : E × E → E := fun z => Q z.2 - z.1
  let L := ContinuousLinearEquiv.refl ℝ E
  let c : ℝ≥0 := 1 / 2
  have hNorm : ‖(L.symm : E →L[ℝ] E)‖ = 1 := ContinuousLinearMap.norm_id
  have hNormNN : ‖(L.symm : E →L[ℝ] E)‖₊ = 1 := Subtype.ext hNorm
  have hc : c < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by rw [hNormNN, inv_one]; norm_num [c]
  have hInv (D : E →L[ℝ] E) (hD : ‖D - (L : E →L[ℝ] E)‖ ≤ c) : D.IsInvertible := by
    change ‖D - ContinuousLinearMap.id ℝ E‖ ≤ (1 : ℝ) / 2 at hD
    obtain ⟨J, hJ, _⟩ := exists_continuousLinearEquiv_of_preconditioned_sub_id_le_half D L
      (by change ‖(ContinuousLinearMap.id ℝ E).comp D - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2
          simpa only [id_comp] using hD)
    exact ⟨J, hJ⟩
  have hSnd : MapsTo (Prod.snd : E × E → E) (ball x₀ (R / 8) ×ˢ ball x₀ R) (ball x₀ R) :=
    fun _ h => h.2
  have hF : ContDiffOn ℝ ∞ F (ball x₀ (R / 8) ×ˢ ball x₀ R) :=
    (hQ.comp contDiff_snd.contDiffOn hSnd).sub contDiff_fst.contDiffOn
  have hPartial (y : E) (_hy : y ∈ ball x₀ (R / 8)) (x : E) (hx : x ∈ ball x₀ R) :
      ‖(fderiv ℝ F (y, x)).comp (inr ℝ E E) - (L : E →L[ℝ] E)‖ ≤ c := by
    have hQx := (hQ x hx).contDiffAt (isOpen_ball.mem_nhds hx)
    have hDF : HasFDerivAt F
        ((fderiv ℝ Q x).comp (snd ℝ E E) - fst ℝ E E) (y, x) :=
      (((hQx.differentiableAt (by simp)).hasFDerivAt).comp (y, x)
        (snd ℝ E E).hasFDerivAt).sub (fst ℝ E E).hasFDerivAt
    change ‖(fderiv ℝ F (y, x)).comp (inr ℝ E E) - ContinuousLinearMap.id ℝ E‖ ≤ (1 : ℝ) / 2
    rw [hDF.fderiv, sub_comp, comp_assoc, snd_comp_inr, fst_comp_inr, comp_id, sub_zero]
    exact hDerivative x hx
  have hResidual (y : E) (hy : y ∈ ball x₀ (R / 8)) :
      ‖F (y, x₀)‖ ≤ (‖(L.symm : E →L[ℝ] E)‖⁻¹ - c) * (R / 2) := by
    change ‖Q x₀ - y‖ ≤ (‖(L.symm : E →L[ℝ] E)‖⁻¹ - (1 : ℝ) / 2) * (R / 2)
    rw [← dist_eq_norm, hNorm, inv_one]
    have hDist : dist x₀ y < R / 8 := by rw [dist_comm]; exact mem_ball.mp hy
    linarith only [dist_triangle (Q x₀) x₀ y, hCenter, hDist]
  obtain ⟨G, hG, hSolve⟩ := exists_contDiff_implicitGraph_on_ball F L x₀ isOpen_ball hR
    hc hInv hF hPartial hResidual
  refine ⟨G, hG, fun y hy => ?_⟩
  obtain ⟨hIn, hEq, hUnique⟩ := hSolve y hy
  exact ⟨hIn, sub_eq_zero.mp hEq, fun x hx he => hUnique x hx (sub_eq_zero.mpr he)⟩

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {B : Type*}

/-- The horizontal radius and angle of a solved slice root, at the same
physical spine coordinate as its reference point. -/
def unitAnnulusNormalizedChartMap (i : Fin A.count) (p₀ : Vec l)
    (z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀)
    (x : ℝ × Vec l × Vec n) : ℝ × Vec l × Vec n :=
  ((z x).1, (z x).2.1, x.2.2)

/-- A raw root radius bound controls the displacement of the chart map,
since extracting the horizontal coordinates leaves the axial coordinate fixed. -/
theorem dist_unitAnnulusNormalizedChartMap_le_dist_raw
    (i : Fin A.count) (p₀ : Vec l)
    (z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀)
    (x : ℝ × Vec l × Vec n) :
    dist (unitAnnulusNormalizedChartMap i p₀ z x) x ≤ dist (z x) (x.1, x.2.1, 0) := by
  simp only [unitAnnulusNormalizedChartMap, Prod.dist_eq, dist_self,
    max_eq_left (dist_nonneg : 0 ≤ dist (z x).2.1 x.2.1)]
  exact max_le_max le_rfl (le_max_left _ _)

/-- The solved horizontal point coordinates invert on a smaller chart ball
when the gauge-substituted chart map is close to the identity. The physical
root equation identifies each lifted point with the same horizontal witness. -/
theorem exists_unitAnnulusNormalizedChartInverse
    (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (h : UnitAnnulusPhysicalBase Γ n → Vec d)
    (g : (ℝ × Vec l × Vec n) → Vec d × B)
    (z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀)
    (x₀ : ℝ × Vec l × Vec n) {R : ℝ} (hR : 0 < R)
    (hz : ContDiffOn ℝ ∞ z (ball x₀ R))
    (hRoot : ∀ x ∈ ball x₀ R, UnitAnnulusPhysicalIsRoot Θ T h (g x).1 (g x).2
      (x.1, A.param i x.2.1, x.2.2) (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)))
    (hCenter : dist (unitAnnulusNormalizedChartMap i p₀ z x₀) x₀ ≤ R / 8)
    (hDerivative : ∀ x ∈ ball x₀ R,
      ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀ z) x -
        ContinuousLinearMap.id ℝ (ℝ × Vec l × Vec n)‖ ≤ 1 / 2) :
    let Q := unitAnnulusNormalizedChartMap i p₀ z
    ∃ G : (ℝ × Vec l × Vec n) → ℝ × Vec l × Vec n,
      ContDiffOn ℝ ∞ G (ball x₀ (R / 8)) ∧ ∀ y ∈ ball x₀ (R / 8),
        let x := G y
        x ∈ ball x₀ R ∧ Q x = y ∧
        (∀ w ∈ ball x₀ R, Q w = y → w = x) ∧
        unitAnnulusHorizontalGraph h (y.1, A.param i y.2.1, y.2.2) =
          ((g x).1 + x.1 • Θ ((g x).2, A.param i x.2.1) +
            T ((g x).2, A.param i x.2.1)
              (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)).2.2, x.2.2) := by
  have hQ : ContDiffOn ℝ ∞ (unitAnnulusNormalizedChartMap i p₀ z) (ball x₀ R) :=
    hz.fst.prodMk (hz.snd.fst.prodMk contDiff_snd.snd.contDiffOn)
  obtain ⟨G, hG, hInverse⟩ := exists_contDiff_rightInverse_on_ball_of_fderiv_sub_id_le_half
    (unitAnnulusNormalizedChartMap i p₀ z) x₀ hR hQ hCenter hDerivative
  refine ⟨G, hG, fun y hy => ?_⟩
  obtain ⟨hIn, hEq, hUnique⟩ := hInverse y hy
  refine ⟨hIn, hEq, hUnique, ?_⟩
  have hPoint := congrArg (fun q : ℝ × Vec l × Vec n =>
    unitAnnulusHorizontalGraph h (q.1, A.param i q.2.1, q.2.2)) hEq
  exact hPoint.symm.trans (Prod.ext (sub_eq_zero.mp (hRoot (G y) hIn).2) rfl)

end

end Schauder.Analyticity
