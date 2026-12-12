import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightChartJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity

/-! # Order-zero angular jets and degree-one projection of link Hölder fields -/

namespace Schauder.Analyticity

open Filter Metric Set MeasureTheory TauCeti Bundle
open scoped Topology NNReal ENNReal ContDiff Manifold

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem exists_core_param (C : AnnularChartCover A) (θ : Γ) :
    ∃ j, ∃ q : C.curvatureChartCore j, A.param (C.index j) q = θ := by
  obtain ⟨j, q, hq, he⟩ := C.covers θ
  exact ⟨j, ⟨q, ball_subset_closedBall hq⟩, he⟩

/-- Evaluation of the global field represented by a compatible curvature tuple. -/
def holderCurvatureEvalL (C : AnnularChartCover A) (α : ℝ≥0) (θ : Γ) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] Vec d :=
  let j := (exists_core_param C θ).choose
  let q := (exists_core_param C θ).choose_spec.choose
  ((HolderSpace.evalCLM q).comp (ContinuousLinearMap.proj j)).comp
    (linkNormalHolderCurvatureSpace C α).subtypeL

theorem holderCurvatureEvalL_chart (C : AnnularChartCover A) (U : linkNormalHolderCurvatureSpace C α)
    (j : Fin C.count) (q : C.curvatureChartCore j) :
    holderCurvatureEvalL C α (A.param (C.index j) q) U = U.val j q := by
  let h := exists_core_param C (A.param (C.index j) q)
  exact ((mem_linkNormalHolderCurvatureSpace C U.val).mp U.property).2
    h.choose h.choose_spec.choose j q h.choose_spec.choose_spec

theorem norm_holderCurvatureEvalL_apply_le (C : AnnularChartCover A)
    (U : linkNormalHolderCurvatureSpace C α) (θ : Γ) : ‖holderCurvatureEvalL C α θ U‖ ≤ ‖U‖ := by
  obtain ⟨j, q, rfl⟩ := exists_core_param C θ
  rw [holderCurvatureEvalL_chart]
  exact ((U.val j).norm_apply_le q).trans (norm_le_pi_norm U.val j)

theorem continuous_holderCurvatureEvalL (C : AnnularChartCover A)
    (U : linkNormalHolderCurvatureSpace C α) : Continuous (fun θ ↦ holderCurvatureEvalL C α θ U) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨j, q, hq, rfl⟩ := C.covers θ
  let x := A.param (C.index j)
  have hsrc : q ∈ x.source := (C.good j).2 (closedBall_subset_closedBall
    (by linarith [(C.good j).1] : C.radius j ≤ 2 * C.radius j) (ball_subset_closedBall hq))
  apply (x.continuousAt_iff_continuousAt_comp_right (x.map_source hsrc)).mpr
  rw [x.left_inv hsrc]
  have hcont : ContinuousOn (fun z ↦ holderCurvatureEvalL C α (x z) U) (C.curvatureChartCore j) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (U.val j).continuous.congr (fun z ↦ (holderCurvatureEvalL_chart C U j z).symm)
  exact (hcont q (ball_subset_closedBall hq)).continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hq) ball_subset_closedBall)

private def cellWeight (A : LinkAtlas l Γ) (i : Fin A.count) : Vec l → ℝ :=
  (A.integrationCell i).indicator fun q ↦ Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det)

private theorem memLp_cellWeight (A : LinkAtlas l Γ) (i : Fin A.count) :
    MemLp (cellWeight A i) 2 volume := by
  let S := A.integrationCell i
  let x := A.param i
  let D (q : Vec l) := Real.sqrt (linkChartMetric x q).det
  have hS := A.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ h ↦ h.1
  have hD : ContinuousOn D S := (A.continuousOn_chartDensity i).mono hsub
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ ↦ TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l) (V := fun θ : Γ ↦ TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hmass := A.setLIntegral_riemannianVolume_param_image hS hsub (fun _ ↦ 1)
  have hfinite : (∫⁻ q in S, ENNReal.ofReal (D q)) < ⊤ := by
    simpa [D, S, x] using hmass.symm.trans_lt (by simp)
  change MemLp (S.indicator fun q ↦ Real.sqrt (D q)) 2 volume
  rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
  apply (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.comp_continuousOn hD).aestronglyMeasurable hS)).2
  have hsquare (q : Vec l) : (Real.sqrt (D q)) ^ 2 = D q := Real.sq_sqrt (Real.sqrt_nonneg _)
  change Integrable (fun q ↦ Real.sqrt (D q) ^ 2) (volume.restrict S)
  simp only [hsquare]
  refine ⟨hD.aestronglyMeasurable hS, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), D] using hfinite

private def curvatureCellField (C : AnnularChartCover A) (i : Fin A.count)
    (U : linkNormalHolderCurvatureSpace C α) (q : Vec l) : Vec d :=
  cellWeight A i q • holderCurvatureEvalL C α (A.param i q) U

private theorem norm_curvatureCellField_le (C : AnnularChartCover A) (i : Fin A.count)
    (U : linkNormalHolderCurvatureSpace C α) (q : Vec l) :
    ‖curvatureCellField C i U q‖ ≤ ‖U‖ * ‖cellWeight A i q‖ := by
  rw [curvatureCellField, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_holderCurvatureEvalL_apply_le C U _) (norm_nonneg _)

private theorem memLp_curvatureCellField (C : AnnularChartCover A) (i : Fin A.count)
    (U : linkNormalHolderCurvatureSpace C α) : MemLp (curvatureCellField C i U) 2 volume := by
  apply ((memLp_cellWeight A i).norm.const_mul ‖U‖).mono' _ (Eventually.of_forall (norm_curvatureCellField_le C i U))
  let S := A.integrationCell i
  have hS := A.measurableSet_integrationCell i
  let x := A.param i
  let f (q : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric x q).det) • holderCurvatureEvalL C α (x q) U
  have heq : curvatureCellField C i U = S.indicator f := by
    funext q
    by_cases h : q ∈ S <;> simp [curvatureCellField, cellWeight, ← show S = A.integrationCell i from rfl, h, f, x]
  rw [heq, aestronglyMeasurable_indicator_iff hS]
  apply ContinuousOn.aestronglyMeasurable _ hS
  have hsub : S ⊆ x.source := fun _ h ↦ h.1
  apply ContinuousOn.mono _ hsub
  exact (Real.continuous_sqrt.comp_continuousOn (A.continuousOn_chartDensity i)).smul
    ((continuous_holderCurvatureEvalL C U).comp_continuousOn x.continuousOn)

private def curvatureCellL (C : AnnularChartCover A) (α : ℝ≥0) (i : Fin A.count) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) := by
  let T (U : linkNormalHolderCurvatureSpace C α) := (memLp_curvatureCellField C i U).toLp _
  let w := (memLp_cellWeight A i).toLp _
  let M : linkNormalHolderCurvatureSpace C α →ₗ[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
    { toFun := T
      map_add' := fun U V ↦ by
        apply Lp.ext
        filter_upwards [(memLp_curvatureCellField C i (U + V)).coeFn_toLp,
          Lp.coeFn_add (T U) (T V), (memLp_curvatureCellField C i U).coeFn_toLp,
          (memLp_curvatureCellField C i V).coeFn_toLp] with q h h' hU hV
        refine h.trans (Eq.trans ?_ h'.symm)
        change _ = T U q + T V q
        change T U q = _ at hU
        change T V q = _ at hV
        rw [hU, hV]
        simp only [curvatureCellField, map_add, smul_add]
      map_smul' := fun c U ↦ by
        apply Lp.ext
        filter_upwards [(memLp_curvatureCellField C i (c • U)).coeFn_toLp,
          Lp.coeFn_smul c (T U), (memLp_curvatureCellField C i U).coeFn_toLp] with q h h' hU
        refine h.trans (Eq.trans ?_ h'.symm)
        change _ = c • T U q
        change T U q = _ at hU
        rw [hU]
        simp only [curvatureCellField, map_smul, smul_comm (cellWeight A i q) c] }
  refine M.mkContinuous ‖w‖ fun U ↦ ?_
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_curvatureCellField C i U).coeFn_toLp, (memLp_cellWeight A i).coeFn_toLp] with q hU hw
  change ‖T U q‖ ≤ ‖U‖ * ‖w q‖
  change T U q = _ at hU
  change w q = _ at hw
  rw [hU, hw]
  exact norm_curvatureCellField_le C i U q

/-- Chartwise weighted order-zero angular jet of a global Hölder field. -/
def holderCurvatureJetL (C : AnnularChartCover A) (α : ℝ≥0) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] LinkJetL2 A 0 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t : LinkJetIndex A 0 ↦ curvatureCellL C α t.2.1)

/-- Orthogonal projection of the order-zero Hölder jet onto the degree-one Jacobi subspace. -/
def holderCurvatureDegreeOneL (C : AnnularChartCover A) (α : ℝ≥0) (k : ℕ) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
  (linkDegreeOneSubspace A k).orthogonalProjectionOnto.comp (holderCurvatureJetL C α)

/-- For a smooth representative this jet is the order-zero smooth Sobolev realization. -/
theorem holderCurvatureJetL_eq_smoothLinkSobolev (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : linkNormalHolderCurvatureSpace C α)
    (v : SmoothNormalSection A) (hrep : ∀ j (q : C.curvatureChartCore j),
      (v.val (A.param (C.index j) q)).val = U.val j q) :
    holderCurvatureJetL C α U = (smoothLinkSobolev A hsphere 0 v).val := by
  apply (smoothLinkSobolev_eq_of_ae A hsphere v ?_).symm
  rintro ⟨j, i, a⟩
  have hj : j = 0 := Fin.ext (by omega)
  subst j
  have hv (θ : Γ) : holderCurvatureEvalL C α θ U = (v.val θ).val := by
    obtain ⟨b, z, rfl⟩ := exists_core_param C θ
    exact (holderCurvatureEvalL_chart C U b z).trans (hrep b z).symm
  filter_upwards [(memLp_curvatureCellField C i U).coeFn_toLp] with q hq
  refine hq.trans ?_
  by_cases h : q ∈ A.integrationCell i <;>
    simp [curvatureCellField, cellWeight, weightedJetComponent, h, hv, linkFrameJet, linkChartJet]

theorem normalizedLinkParameter_iff_holderCurvatureDegreeOneL (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : linkNormalHolderCurvatureSpace C α)
    (v : SmoothNormalSection A) (hrep : ∀ j (q : C.curvatureChartCore j),
      (v.val (A.param (C.index j) q)).val = U.val j q) (b : ↥(linkDegreeOneSubspace A k)) :
    normalizedLinkParameter A k v b ↔ holderCurvatureDegreeOneL C α k U = b := by
  rw [normalizedLinkParameter_iff_projection hsphere, holderCurvatureDegreeOneL,
    ContinuousLinearMap.comp_apply, holderCurvatureJetL_eq_smoothLinkSobolev C hsphere U v hrep]

/-- Inclusion of a compact curvature core into its enlarged height chart. -/
def AnnularChartCover.coreToHeight (C : AnnularChartCover A) (j : Fin C.count)
    (q : C.curvatureChartCore j) : C.heightChartOpens j :=
  ⟨q.val, closedBall_subset_ball (by linarith [(C.good j).1] : C.radius j < 2 * C.radius j) q.property⟩

private def heightValueOnCoreL (C : AnnularChartCover A) (hα : α ≤ 1) (j : Fin C.count) :
    CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d) →L[ℝ] HolderSpace α (C.curvatureChartCore j) (Vec d) :=
  (HolderSpace.compLipschitzL (C.coreToHeight j) (show LipschitzWith 1 (C.coreToHeight j) from
    (show Isometry (C.coreToHeight j) from fun _ _ ↦ rfl).lipschitzWith)).comp
    (holderHeightChartValueL (convex_ball _ _) hα)

private theorem heightValueOnCoreL_apply (C : AnnularChartCover A) (hα : α ≤ 1) (j : Fin C.count)
    (V : CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d)) (q : C.curvatureChartCore j) :
    heightValueOnCoreL C hα j V q = V (C.coreToHeight j q) := by
  simp only [heightValueOnCoreL, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply]
  exact holderHeightChartValueL_apply (convex_ball _ _) hα V (C.coreToHeight j q)

/-- Forget two derivatives and restrict a global normal height to the compact chart cores. -/
def holderHeightToCurvatureL (C : AnnularChartCover A) (hα : α ≤ 1) :
    linkNormalHolderHeightSpace C α →L[ℝ] linkNormalHolderCurvatureSpace C α := by
  let T := (ContinuousLinearMap.piMap (heightValueOnCoreL C hα)).comp
    (linkNormalHolderHeightSpace C α).subtypeL
  refine T.codRestrict _ fun V ↦ ?_
  obtain ⟨v, hv, _⟩ := linkNormalHolderHeightSpace_existsUnique_section C V
  have he (j) (q : C.curvatureChartCore j) : T V j q = (v (A.param (C.index j) q)).val :=
    (heightValueOnCoreL_apply C hα j (V.val j) q).trans (hv j (C.coreToHeight j q)).symm
  refine (mem_linkNormalHolderCurvatureSpace C _).mpr ⟨fun j q ↦ (he j q).symm ▸ (v _).property, ?_⟩
  intro i p j q heq
  rw [he i p, he j q, heq]

theorem holderHeightToCurvatureL_apply (C : AnnularChartCover A) (hα : α ≤ 1)
    (V : linkNormalHolderHeightSpace C α) (j) (q : C.curvatureChartCore j) :
    (holderHeightToCurvatureL C hα V).val j q = V.val j (C.coreToHeight j q) :=
  heightValueOnCoreL_apply C hα j _ q

/-- Angular degree-one projection of a global normal height. -/
def holderHeightDegreeOneL (C : AnnularChartCover A) (hα : α ≤ 1) (k : ℕ) :
    linkNormalHolderHeightSpace C α →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
  (holderCurvatureDegreeOneL C α k).comp (holderHeightToCurvatureL C hα)

theorem holderCurvatureDegreeOneL_heightToCurvature (C : AnnularChartCover A) (hα : α ≤ 1)
    (k : ℕ) (V : linkNormalHolderHeightSpace C α) :
    holderCurvatureDegreeOneL C α k (holderHeightToCurvatureL C hα V) = holderHeightDegreeOneL C hα k V := rfl

theorem normalizedLinkParameter_iff_holderHeightDegreeOneL (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (V : linkNormalHolderHeightSpace C α)
    (v : SmoothNormalSection A) (hrep : ∀ j (q : C.heightChartOpens j),
      (v.val (A.param (C.index j) q)).val = V.val j q) (b : ↥(linkDegreeOneSubspace A k)) :
    normalizedLinkParameter A k v b ↔ holderHeightDegreeOneL C hα k V = b := by
  apply normalizedLinkParameter_iff_holderCurvatureDegreeOneL C hsphere (holderHeightToCurvatureL C hα V) v _ b
  intro j q
  exact (hrep j (C.coreToHeight j q)).trans (holderHeightToCurvatureL_apply C hα V j q).symm

end

end Schauder.Analyticity
