import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral
import Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity

/-! # Signed Riemannian integrals on the precompact link partition -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set

open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private LinkAtlas.isFiniteMeasure_riemannianVolume LinkAtlas.measurableSet_image_integrationCell
  LinkAtlas.iUnion_image_integrationCell LinkAtlas.pairwiseDisjoint_image_integrationCell
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The link function whose value on each cell is the prescribed value in
the underlying unrestricted chart. -/
noncomputable def simonPrecompactAngularFunction (D : AnnularChartCover A)
    (g : Fin D.count → Vec l → ℝ) : Γ → ℝ :=
  relativeLinkAreaDensity (momentCoverAtlas D)
    (fun i x => Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * g i x)

theorem simonPrecompactAngularFunction_param (D : AnnularChartCover A) (g : Fin D.count → Vec l → ℝ)
    {i : Fin D.count} {x : Vec l} (hx : x ∈ simonPrecompactAngularCell D i) :
    simonPrecompactAngularFunction D g (A.param (D.index i) x) = g i x := by
  let A' := momentCoverAtlas D
  change relativeLinkAreaDensity A' _ (A'.param i x) = _
  rw [relativeLinkAreaDensity_param A' _ hx]
  have hm := (Real.sqrt_pos.mpr (A'.posDef_chartMetric hx.1).det_pos).ne'
  exact mul_div_cancel_left₀ _ hm

/-- The signed integral of a coefficient that is continuous on each parent
chart is the sum of the chart integrals with the induced volume densities. -/
theorem integral_simonPrecompactAngularFunction (D : AnnularChartCover A)
    (g : Fin D.count → Vec l → ℝ) (hg : ∀ i, ContinuousOn (g i) (A.param (D.index i)).source) :
    (∫ θ, simonPrecompactAngularFunction D g θ ∂A.riemannianVolume) =
      ∑ i, ∫ x in simonPrecompactAngularCell D i, Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * g i x := by
  let A' := momentCoverAtlas D
  let f := simonPrecompactAngularFunction D g
  let : IsFiniteMeasure A'.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A'
  have hI (i : Fin D.count) : IntegrableOn f (A'.param i '' A'.integrationCell i) A'.riemannianVolume := by
    let e := A.param (D.index i)
    let K := closedBall (D.center i) (D.radius i)
    have hK : K ⊆ e.source := closedBall_subset_simonAngularSource D i
    have hKt : e '' K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hK hx)
    have hec : IsCompact (e '' K) := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hK)
    have hgc : ContinuousOn (fun θ => g i (e.symm θ)) (e '' K) :=
      (hg i).comp (e.symm.continuousOn.mono hKt) (fun _ hx => e.map_target (hKt hx))
    have hpart : A'.param i '' A'.integrationCell i ⊆ e '' K :=
      image_mono (simonPrecompactAngularCell_subset_closedBall D i)
    refine ((hgc.integrableOn_compact hec).mono_set hpart).congr_fun ?_ (LinkAtlas.measurableSet_image_integrationCell A' i)
    rintro _ ⟨x,hx,rfl⟩
    change g i (e.symm (e x)) = f (A.param (D.index i) x)
    rw [e.left_inv (hK (simonPrecompactAngularCell_subset_closedBall D i hx))]
    exact (simonPrecompactAngularFunction_param D g hx).symm
  rw [A.riemannianVolume_eq_for_other_atlas A']
  calc
    (∫ θ, f θ ∂A'.riemannianVolume) = ∑ i, ∫ θ in A'.param i '' A'.integrationCell i, f θ ∂A'.riemannianVolume := by
      rw [← integral_iUnion_fintype (LinkAtlas.measurableSet_image_integrationCell A')
        (LinkAtlas.pairwiseDisjoint_image_integrationCell A') hI, LinkAtlas.iUnion_image_integrationCell, setIntegral_univ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [A'.setIntegral_riemannianVolume_param_image (A'.measurableSet_integrationCell i) (fun _ hx => hx.1)]
      apply setIntegral_congr_fun (A'.measurableSet_integrationCell i)
      intro x hx
      exact congrArg (_ * ·) (simonPrecompactAngularFunction_param D g hx)


/-- If a continuous raw chart coefficient is the product of a nonzero
scalar, the chart volume density, and an intrinsic coefficient, summing
its Euclidean cell integrals gives the signed intrinsic link integral. -/
theorem sum_integral_simonPrecompactAngularCell_eq_mul_integral (D : AnnularChartCover A)
    (F g : Fin D.count → Vec l → ℝ) {a : ℝ} (ha : a ≠ 0)
    (hF : ∀ i, ContinuousOn (F i) (A.param (D.index i)).source)
    (heq : ∀ i x, x ∈ (A.param (D.index i)).source →
      F i x = a * Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * g i x) :
    (∑ i, ∫ x in simonPrecompactAngularCell D i, F i x) =
      a * (∫ θ, simonPrecompactAngularFunction D g θ ∂A.riemannianVolume) := by
  let m (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  have hg (i) : ContinuousOn (g i) (A.param (D.index i)).source := by
    have hden : ContinuousOn (fun x => a * m i x) (A.param (D.index i)).source :=
      continuousOn_const.mul (A.continuousOn_chartDensity (D.index i))
    have hne (x) (hx : x ∈ (A.param (D.index i)).source) : a * m i x ≠ 0 :=
      mul_ne_zero ha (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
    apply ((hF i).div hden hne).congr
    intro x hx
    change g i x = F i x / (a * m i x)
    exact ((div_eq_iff (hne x hx)).2 ((heq i x hx).trans (mul_comm _ _))).symm
  rw [integral_simonPrecompactAngularFunction D g hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  exact (heq i x (closedBall_subset_simonAngularSource D i (simonPrecompactAngularCell_subset_closedBall D i hx))).trans
    (mul_assoc _ _ _)

end Schauder.Analyticity
