import Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint

/-! # Changing the angular integration partition for a compatible scalar -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private AnnularChartCover.continuous_of_core_pullback from Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint
open private LinkAtlas.isFiniteMeasure_riemannianVolume from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A compatible scalar on the closed chart cores has the same signed link
integral using the precompact cells or the smooth partition of unity. Both
chart integrals use the density of the reference link. -/
theorem AnnularChartCover.sum_integral_precompactAngularCell_eq_partition
    (D : AnnularChartCover A) (g : Fin D.count → Vec l → ℝ)
    (hg : ∀ i, ContinuousOn (g i) (closedBall (D.center i) (D.radius i)))
    (hcompat : ∀ i j x y, x ∈ closedBall (D.center i) (D.radius i) →
      y ∈ closedBall (D.center j) (D.radius j) →
      A.param (D.index i) x = A.param (D.index j) y → g i x = g j y) :
    let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
    (∑ i, ∫ x in simonPrecompactAngularCell D i, μ i x * g i x) =
      ∑ i, ∫ x in ball (D.center i) (D.radius i),
        μ i x * (D.angularAdjointPartition i (A.param (D.index i) x) * g i x) := by
  intro μ
  let _ := A.chartedSpace
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let e (i : Fin D.count) := A.param (D.index i)
  let f := simonPrecompactAngularFunction D g
  have hparam (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      f (e i x) = g i x := by
    obtain ⟨j, y, hy, he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) (e i x)).exists
    change e j y = e i x at he
    rw [← he]
    exact (simonPrecompactAngularFunction_param D g hy).trans
      (hcompat j i y x (simonPrecompactAngularCell_subset_closedBall D j hy) hx he)
  have hcont : Continuous f := AnnularChartCover.continuous_of_core_pullback D f fun i =>
    ((hg i).mono ball_subset_closedBall).congr fun x hx => hparam i x (ball_subset_closedBall hx)
  have hcell : (∫ θ, f θ ∂A.riemannianVolume) =
      ∑ i, ∫ x in simonPrecompactAngularCell D i, μ i x * g i x := by
    let G (i : Fin D.count) (x : Vec l) := f (e i x)
    have hG : simonPrecompactAngularFunction D G = f := by
      funext θ
      obtain ⟨i, x, hx, he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
      change e i x = θ at he
      rw [← he]
      exact simonPrecompactAngularFunction_param D G hx
    rw [← hG, integral_simonPrecompactAngularFunction D G
      (fun i => hcont.comp_continuousOn (e i).continuousOn)]
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
    intro x hx
    exact congrArg (μ i x * ·) (hparam i x (simonPrecompactAngularCell_subset_closedBall D i hx))
  rw [← hcell]
  let ρ := D.angularAdjointPartition
  have hsum (θ : Γ) : f θ = ∑ i, ρ i θ * f θ := by
    rw [← Finset.sum_mul, D.sum_angularAdjointPartition, one_mul]
  have hInt (i : Fin D.count) : Integrable (fun θ => ρ i θ * f θ) A.riemannianVolume :=
    ((ρ i).property.continuous.mul hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae (Eventually.of_forall hsum), integral_finsetSum _ (fun i _ => hInt i)]
  apply Finset.sum_congr rfl
  intro i _
  have hz (θ : Γ) (hθ : θ ∉ e i '' ball (D.center i) (D.radius i)) : ρ i θ * f θ = 0 := by
    have hρ : ρ i θ = 0 := image_eq_zero_of_notMem_tsupport
      (fun hn => hθ (D.angularAdjointPartition_subordinate i hn))
    rw [hρ, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    A.setIntegral_riemannianVolume_param_image measurableSet_ball
      (ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D i))]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  exact congrArg (fun z => μ i x * (ρ i (e i x) * z)) (hparam i x (ball_subset_closedBall hx))

end
end Schauder.Analyticity
