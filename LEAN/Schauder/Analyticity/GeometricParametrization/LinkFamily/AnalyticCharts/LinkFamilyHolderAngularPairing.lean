import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! # The angular pairing of compatible Hölder curvature fields -/

namespace Schauder.Analyticity

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff InnerProductSpace Manifold NNReal

open private cellWeight curvatureCellField memLp_curvatureCellField curvatureCellL from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
open private zeroLinkJetIndexEquiv LinkAtlas.isFiniteMeasure_riemannianVolume
  LinkAtlas.measurableSet_image_integrationCell LinkAtlas.pairwiseDisjoint_image_integrationCell
  LinkAtlas.iUnion_image_integrationCell from
  Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 850000 in
/-- The order-zero angular pairing of compatible Hölder fields is the
integral of their inner product against the induced link volume. -/
theorem inner_holderCurvatureJetL_eq_integral (C : AnnularChartCover A)
    (u v : linkNormalHolderCurvatureSpace C α) :
    ⟪holderCurvatureJetL C α u, holderCurvatureJetL C α v⟫_ℝ =
      ∫ θ, ⟪holderCurvatureEvalL C α θ u, holderCurvatureEvalL C α θ v⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let F (θ : Γ) := ⟪holderCurvatureEvalL C α θ u, holderCurvatureEvalL C α θ v⟫_ℝ
  have hF : Integrable F A.riemannianVolume :=
    ((continuous_holderCurvatureEvalL C u).inner
      (continuous_holderCurvatureEvalL C v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace F)
  let e := zeroLinkJetIndexEquiv A
  let J := holderCurvatureJetL C α
  have hCell (i : Fin A.count) : ⟪J u (e.symm i), J v (e.symm i)⟫_ℝ =
      ∫ θ in (A.param i) '' A.integrationCell i, F θ ∂A.riemannianVolume := by
    change ⟪curvatureCellL C α i u, curvatureCellL C α i v⟫_ℝ = _
    have hMeas := A.measurableSet_integrationCell i
    rw [A.setIntegral_riemannianVolume_param_image hMeas (fun _ h => h.1),
      MeasureTheory.L2.inner_def, ← integral_indicator hMeas]
    apply integral_congr_ae
    filter_upwards [(memLp_curvatureCellField C i u).coeFn_toLp,
      (memLp_curvatureCellField C i v).coeFn_toLp] with p hu hv
    change curvatureCellL C α i u p = _ at hu
    change curvatureCellL C α i v p = _ at hv
    rw [hu, hv]
    by_cases hp : p ∈ A.integrationCell i
    · simp only [curvatureCellField, cellWeight, indicator_of_mem hp, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, ← pow_two, Real.sq_sqrt (Real.sqrt_nonneg _), F]
    · simp only [curvatureCellField, cellWeight, indicator_of_notMem hp, zero_smul, inner_zero_left]
  calc
    ⟪J u, J v⟫_ℝ = ∑ t, ⟪J u t, J v t⟫_ℝ := PiLp.inner_apply _ _
    _ = ∑ i, ⟪J u (e.symm i), J v (e.symm i)⟫_ℝ :=
      Fintype.sum_equiv e _ _ fun t => by rw [e.symm_apply_apply]
    _ = ∑ i, ∫ θ in (A.param i) '' A.integrationCell i, F θ ∂A.riemannianVolume :=
      Finset.sum_congr rfl fun i _ => hCell i
    _ = ∫ θ, F θ ∂A.riemannianVolume := by
      rw [← integral_iUnion_fintype (LinkAtlas.measurableSet_image_integrationCell A)
        (LinkAtlas.pairwiseDisjoint_image_integrationCell A) (fun _ => hF.integrableOn),
        LinkAtlas.iUnion_image_integrationCell A, setIntegral_univ]

/-- Every compatible Hölder curvature field is determined by its order-zero
angular jet. -/
theorem holderCurvatureJetL_injective (C : AnnularChartCover A) :
    Function.Injective (holderCurvatureJetL C α) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : Measure.IsOpenPosMeasure A.riemannianVolume := by
    change Measure.IsOpenPosMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  let f (θ : Γ) := holderCurvatureEvalL C α θ u
  have hcont : Continuous f := continuous_holderCurvatureEvalL C u
  have hInt : Integrable (fun θ => ‖f θ‖ ^ 2) A.riemannianVolume :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPair := inner_holderCurvatureJetL_eq_integral C u u
  rw [hu, inner_zero_left] at hPair
  have hZero : (∫ θ, ‖f θ‖ ^ 2 ∂A.riemannianVolume) = 0 := by
    simpa only [real_inner_self_eq_norm_sq, f] using hPair.symm
  have hf : f =ᵐ[A.riemannianVolume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun θ => sq_nonneg ‖f θ‖) hInt).mp hZero] with θ hθ
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hθ)
  have heq : f = 0 := Measure.eq_of_ae_eq hf hcont continuous_const
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro p
  have h := congrFun heq (A.param (C.index j) p)
  change holderCurvatureEvalL C α (A.param (C.index j) p) u = _ at h
  rwa [holderCurvatureEvalL_chart] at h

end Schauder.Analyticity
