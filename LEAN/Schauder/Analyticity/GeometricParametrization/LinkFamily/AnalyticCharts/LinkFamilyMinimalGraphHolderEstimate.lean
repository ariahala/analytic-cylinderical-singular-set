import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjectionVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGeometricCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderChartReference
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight

/-! # Hölder bounds for the first jet, inverse metric and normal projector of a small graph -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology InnerProductSpace

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem exists_holderField_of_lipschitzOnWith {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set (Vec l)} {f : Vec l → F} {η : ℝ}
    (hα : α ≤ 1) (hη : 0 ≤ η) (hL : LipschitzOnWith η.toNNReal f K)
    (hM : ∀ q ∈ K, ‖f q‖ ≤ η) :
    ∃ W : HolderSpace α K F, (∀ q : K, W q = f q) ∧ ‖W‖ ≤ 4 * η := by
  let b : BoundedContinuousFunction K F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : K => f q) hL.continuousOn.domRestrict η (fun q => hM q q.property)
  have hM' (q : Vec l) (hq : q ∈ K) : ‖f q‖ ≤ (η.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hη]
    exact hM q hq
  have hH := (hL.holderOnWith_of_norm_le hM' hα).holderWith
  let W : HolderSpace α K F := HolderSpace.ofBoundedContinuousFunction b hH.memHolder
  refine ⟨W, fun _ => rfl, (HolderSpace.norm_le_of_norm_le_of_holderWith hη
    (fun q => hM q q.property) (f := W) hH).trans ?_⟩
  push_cast
  rw [Real.coe_toNNReal _ hη]
  linarith

/-- A chartwise `C²` bound gives the same linear Hölder norm bound for the height
and each coordinate first derivative on a convex subset of the chart. -/
theorem exists_holderFields_linkChartFirstJet_of_c2_section_bound
    (i : Fin A.count) {K : Set (Vec l)} (hconv : Convex ℝ K)
    (hα : α ≤ 1) (v : NormalSection Γ)
    (hv : ∀ q ∈ K, ContDiffAt ℝ 2 (fun p => (v (A.param i p)).val) q)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ (m : Fin 3), ∀ q ∈ K,
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v (A.param i p)).val) q‖ < η) :
    ∃ (W : HolderSpace α K (Vec d)) (D : Fin l → HolderSpace α K (Vec d)),
      (∀ q : K, W q = (v (A.param i q)).val) ∧
      (∀ a (q : K), D a q = chartPartial a (fun p => (v (A.param i p)).val) q) ∧
      ‖W‖ ≤ 4 * η ∧ ‖D‖ ≤ 4 * η := by
  let u (q : Vec l) := (v (A.param i q)).val
  have h0 (q : Vec l) (hq : q ∈ K) : ‖u q‖ ≤ η := by
    simpa only [Fin.val_zero, norm_iteratedFDeriv_zero] using (hsmall 0 q hq).le
  have h1 (q : Vec l) (hq : q ∈ K) : ‖fderiv ℝ u q‖ ≤ η := by
    simpa only [Fin.val_one, norm_iteratedFDeriv_one] using (hsmall 1 q hq).le
  have hL : LipschitzOnWith η.toNNReal u K :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q hq => (hv q hq).differentiableAt (by norm_num)) fun q hq => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hη]
        exact h1 q hq
  have hDL : LipschitzOnWith η.toNNReal (fderiv ℝ u) K :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q hq => ((hv q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      fun q hq => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hη,
          ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hsmall 2 q hq).le
  obtain ⟨W, hW, hWnorm⟩ := exists_holderField_of_lipschitzOnWith hα hη hL h0
  have hD (a : Fin l) : ∃ D : HolderSpace α K (Vec d),
      (∀ q : K, D q = chartPartial a u q) ∧ ‖D‖ ≤ 4 * η := by
    let e : Vec l := EuclideanSpace.single a 1
    have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one a
    have he' : ‖e‖₊ = 1 := NNReal.eq he
    have hE : LipschitzWith 1 (fun L : Vec l →L[ℝ] Vec d => L e) := by
      rw [← he']
      exact ContinuousLinearMap.lipschitzWith_apply e
    apply exists_holderField_of_lipschitzOnWith (f := chartPartial a u) hα hη
    · rw [← one_mul η.toNNReal]
      exact hE.comp_lipschitzOnWith hDL
    · intro q hq
      calc
        _ ≤ ‖fderiv ℝ u q‖ * ‖e‖ := (fderiv ℝ u q).le_opNorm e
        _ ≤ η := by simpa only [he, mul_one] using h1 q hq
  choose D hDval hDnorm using hD
  exact ⟨W, D, hW, hDval, hWnorm, (pi_norm_le_iff_of_nonneg (by positivity)).2 hDnorm⟩

/-- The first-jet Hölder estimate for a smooth normal section. -/
theorem exists_holderFields_linkChartFirstJet_of_c2_bound
    (i : Fin A.count) {K : Set (Vec l)} (hconv : Convex ℝ K)
    (hsrc : K ⊆ (A.param i).source) (hα : α ≤ 1) (v : SmoothNormalSection A)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ (m : Fin 3), ∀ q ∈ K,
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param i p)).val) q‖ < η) :
    ∃ (W : HolderSpace α K (Vec d)) (D : Fin l → HolderSpace α K (Vec d)),
      (∀ q : K, W q = (v.val (A.param i q)).val) ∧
      (∀ a (q : K), D a q = chartPartial a (fun p => (v.val (A.param i p)).val) q) ∧
      ‖W‖ ≤ 4 * η ∧ ‖D‖ ≤ 4 * η :=
  exists_holderFields_linkChartFirstJet_of_c2_section_bound i hconv hα v.val
    (fun _ hq => (v.property i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsrc hq))) hη hsmall

/-- The projected value of a represented height on the compact chart cores has
Hölder norm at most four times the enlarged-chart `C²` bound. -/
theorem norm_holderHeightToCurvatureL_represented_le
    (C : AnnularChartCover A) (hα : α ≤ 1) (v : NormalSection Γ)
    (V : linkNormalHolderHeightSpace C α)
    (hrep : ∀ j (p : C.heightChartOpens j), V.val j p = (v (A.param (C.index j) p)).val)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ (j : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center j) (2 * C.radius j),
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v (A.param (C.index j) p)).val) q‖ < η) :
    ‖holderHeightToCurvatureL C hα V‖ ≤ 4 * η := by
  let U := holderHeightToCurvatureL C hα V
  change ‖U.val‖ ≤ 4 * η
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  have hsub : C.curvatureChartCore j ⊆ closedBall (C.center j) (2 * C.radius j) :=
    closedBall_subset_closedBall (by linarith only [(C.good j).1])
  have hv (q : Vec l) (hq : q ∈ C.curvatureChartCore j) :
      ContDiffAt ℝ 2 (fun p => (v (A.param (C.index j) p)).val) q :=
    ((V.val j).contDiffOn (fun p => (hrep j p).symm)).contDiffAt
      ((C.heightChartOpens j).isOpen.mem_nhds (C.coreToHeight j ⟨q, hq⟩).property)
  obtain ⟨W, _, hW, _, hWnorm, _⟩ := exists_holderFields_linkChartFirstJet_of_c2_section_bound
    (C.index j) (K := C.curvatureChartCore j) (convex_closedBall _ _) hα v hv hη
    (fun m q hq => hsmall j m q (hsub hq))
  have he : U.val j = W := by
    apply HolderSpace.ext
    intro q
    rw [hW q]
    exact (holderHeightToCurvatureL_apply C hα V j q).trans
      (hrep j (C.coreToHeight j q))
  rw [he]
  exact hWnorm

/-- The projected value estimate for the chart height of a smooth normal section. -/
theorem norm_holderHeightToCurvatureL_smoothLinkHolderHeight_le
    (C : AnnularChartCover A) (hα : α ≤ 1) (v : SmoothNormalSection A)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ (j : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center j) (2 * C.radius j),
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param (C.index j) p)).val) q‖ < η) :
    ‖holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα v)‖ ≤ 4 * η :=
  norm_holderHeightToCurvatureL_represented_le C hα v.val (smoothLinkHolderHeight C hα v)
    (smoothLinkHolderHeight_apply C hα v) hη hsmall

open private isUnit_holderChartGram_det from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGeometricCurvature

private abbrev FirstJet (K : Set (Vec l)) (α : ℝ≥0) (d : ℕ) :=
  HolderSpace α K (Vec d) × (Fin l → HolderSpace α K (Vec d))

private def graphTangents {K : Set (Vec l)} (x₀ : HolderSpace α K (Vec d))
    (G₀ : Fin l → HolderSpace α K (Vec d)) (z : FirstJet K α d) (a : Fin l) :=
  holderSphericalNormalizationFirstChartJet (holderNormalGraphScale z.1) (x₀ + z.1) (G₀ a + z.2 a)

private def graphFrame {K : Set (Vec l)} (x₀ : HolderSpace α K (Vec d))
    (G₀ : Fin l → HolderSpace α K (Vec d)) (z : FirstJet K α d) :
    Fin (l + 1) → HolderSpace α K (Vec d) :=
  Fin.cons (holderNormalGraphPosition x₀ z.1) (graphTangents x₀ G₀ z)

private def graphCoefficients {K : Set (Vec l)} (x₀ : HolderSpace α K (Vec d))
    (G₀ : Fin l → HolderSpace α K (Vec d)) (z : FirstJet K α d) :
    (Fin l → Fin l → HolderSpace α K ℝ) × HolderSpace α K (Vec d →L[ℝ] Vec d) :=
  ((fun a b => (holderChartGram (graphTangents x₀ G₀ z))⁻¹ a b),
    holderChartNormalProjection (graphFrame x₀ G₀ z))

private theorem analyticAt_graphCoefficients {K : Set (Vec l)} [CompactSpace K] [Nonempty K]
    (x₀ : HolderSpace α K (Vec d)) (G₀ : Fin l → HolderSpace α K (Vec d)) (hα₀ : 0 < α)
    (hpos : ∀ q : K, (Matrix.gram ℝ (fun c => graphTangents x₀ G₀ 0 c q)).det ≠ 0)
    (haug₀ : ∀ q : K, (Matrix.gram ℝ (fun c => graphFrame x₀ G₀ 0 c q)).det ≠ 0) :
    AnalyticAt ℝ (graphCoefficients x₀ G₀) 0 := by
  let J := FirstJet K α d
  let T := graphTangents x₀ G₀
  let θ (z : J) := holderNormalGraphPosition x₀ z.1
  let V := graphFrame x₀ G₀
  have hlow : AnalyticAt ℝ (fun z : J => z.1) 0 := analyticAt_fst
  have hT : AnalyticAt ℝ T 0 := by
    apply AnalyticAt.pi
    intro c
    let ev : (Fin l → HolderSpace α K (Vec d)) →L[ℝ] HolderSpace α K (Vec d) := ContinuousLinearMap.proj c
    have hz : AnalyticAt ℝ (fun z : J => z.2 c) 0 :=
      (ev.analyticAt 0).comp (f := fun z : J => z.2) (x := (0 : J)) analyticAt_snd
    have hg : AnalyticAt ℝ (fun z : J => G₀ c + z.2 c) 0 := analyticAt_const.add hz
    exact (analyticAt_holderNormalizedNormalGraphJets x₀ hlow rfl hg hg hg).1
  have hθ : AnalyticAt ℝ θ 0 := by
    let S := (ContinuousLinearMap.lsmul ℝ ℝ (E := Vec d)).compHolder₂ (α := α) (X := K)
    have hscale : AnalyticAt ℝ (fun z : J => holderNormalGraphScale z.1) 0 :=
      analyticAt_holderNormalGraphScale_zero.comp_of_eq hlow rfl
    have hY : AnalyticAt ℝ (fun z : J => x₀ + z.1) 0 := analyticAt_const.add hlow
    exact (S.analyticAt_bilinear (_, _)).comp₂ hscale hY
  have hframe : AnalyticAt ℝ V 0 := by
    apply AnalyticAt.pi
    intro c
    refine Fin.cases ?_ (fun a => ?_) c
    · simpa only [V, graphFrame, Fin.cons_zero] using hθ
    · simpa only [V, graphFrame, Fin.cons_succ] using (analyticAt_pi_iff.mp hT a)
  apply AnalyticAt.prod
  · exact AnalyticAt.pi fun a => AnalyticAt.pi fun b =>
      (analyticAt_inverseHolderChartGram_apply hα₀ (T 0) hpos a b).comp hT
  · exact (analyticAt_holderChartNormalProjection hα₀ (V 0) haug₀).comp hframe

private theorem gram_graphFrame_det_ne_zero {K : Set (Vec l)}
    {Λ : Set (Vec d)} (f : Vec l → Λ) (X : HolderSpace α K (Vec d)) (T : Fin l → HolderSpace α K (Vec d))
    (hX : ∀ q : K, X q = (f q).val) (hT : ∀ a (q : K), T a q = linkChartVector f a q)
    (hunit : ∀ q : Vec l, ‖(f q).val‖ = 1)
    (hd : ∀ q : K, DifferentiableAt ℝ (fun y => (f y).val) q)
    (hreg : ∀ q : K, Function.Injective (fderiv ℝ (fun y => (f y).val) q)) (q : K) :
    (Matrix.gram ℝ (fun a => (Fin.cons X T : Fin (l + 1) → HolderSpace α K (Vec d)) a q)).det ≠ 0 := by
  have he : (fun a => (Fin.cons X T : Fin (l + 1) → HolderSpace α K (Vec d)) a q) =
      Fin.cons ((f q).val) (fun a => linkChartVector f a q) := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [Fin.cons_zero] using hX q
    · simpa only [Fin.cons_succ] using hT b q
  rw [he]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (linearIndependent_sphericalChartFrame
    (f := fun y => (f y).val) (p := q.val) hunit (hd q) (hreg q))

private theorem graphFrame_apply {K : Set (Vec l)} (i : Fin A.count)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hsrc : K ⊆ (A.param i).source)
    (x₀ : HolderSpace α K (Vec d)) (G₀ : Fin l → HolderSpace α K (Vec d))
    (hx : ∀ q : K, x₀ q = (A.param i q).val)
    (hG : ∀ a (q : K), G₀ a q = linkChartVector (A.param i) a q)
    (v : SmoothNormalSection A) (W : HolderSpace α K (Vec d)) (D : Fin l → HolderSpace α K (Vec d))
    (hW : ∀ q : K, W q = (v.val (A.param i q)).val)
    (hD : ∀ a (q : K), D a q = chartPartial a (fun y => (v.val (A.param i y)).val) q)
    (hscaleZ : ∀ q : K, ⟪x₀ q, W q⟫_ℝ = 0 → holderNormalGraphScale W q = ‖x₀ q + W q‖⁻¹) :
    (∀ q : K, holderNormalGraphPosition x₀ W q = (linkNormalGraphChart A v.val i q).val) ∧
    (∀ c (q : K), graphTangents x₀ G₀ (W, D) c q = linkChartVector (linkNormalGraphChart A v.val i) c q) ∧
    (∀ q : K, DifferentiableAt ℝ (fun y => linkDirection v.val (A.param i y)) q) := by
  let u (q : Vec l) := (v.val (A.param i q)).val
  let x (q : Vec l) := (A.param i q).val
  let Y := x + u
  have horth (q : K) : ⟪x₀ q, W q⟫_ℝ = 0 := by
    rw [hx, hW]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_insert _ (linkVelocities Γ (A.param i q)))) (v.val (A.param i q)).property
  have hYne (q : K) : Y q ≠ 0 := by
    intro he
    have h := linkDirection_mem_sphere v.val (A.param i q) (hsphere _)
    change dist (‖Y q‖⁻¹ • Y q) 0 = 1 at h
    simp [he] at h
  have hxD (q : K) : DifferentiableAt ℝ x q := ((A.smooth_param i 1).contDiffAt
    ((A.param i).open_source.mem_nhds (hsrc q.property))).differentiableAt one_ne_zero
  have huD (q : K) : DifferentiableAt ℝ u q := ((v.property i 1).contDiffAt
    ((A.param i).open_source.mem_nhds (hsrc q.property))).differentiableAt one_ne_zero
  have hs (q : K) : holderNormalGraphScale W q = ‖Y q‖⁻¹ := by
    rw [hscaleZ q (horth q), hx, hW]
    rfl
  refine ⟨?_, ?_, fun q => ((((hxD q).add (huD q)).norm ℝ (hYne q)).inv (norm_ne_zero_iff.mpr
    (hYne q))).smul ((hxD q).add (huD q))⟩
  · intro q
    simp only [holderNormalGraphPosition, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, hs, HolderSpace.add_apply, hx, hW]
    rfl
  · intro c q
    have hg : (G₀ c + D c) q = chartPartial c Y q := by
      rw [HolderSpace.add_apply, hG, hD]
      simp only [Y, chartPartial, fderiv_add (hxD q) (huD q), add_apply]
      rfl
    change holderSphericalNormalizationFirstChartJet _ _ _ q = _
    rw [holderSphericalNormalizationFirstChartJet_apply, hg, hs, HolderSpace.add_apply, hx, hW]
    exact (chartPartial_sphericalNormalization ((hxD q).add (huD q)) (hYne q) c).symm

private theorem norm_sub_zero_le_of_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F} {U : Set E} {L : ℝ≥0}
    (hL : LipschitzOnWith L f U) {z : E} (hz : z ∈ U) (hzero : 0 ∈ U) :
    ‖f z - f 0‖ ≤ (L : ℝ) * ‖z‖ := by
  simpa only [dist_eq_norm (f z), dist_zero_right] using hL.dist_le_mul z hz 0 hzero

/-- On a fixed compact convex subchart, a small `C²` bound controls the change in
the inverse metric and the ambient normal projector of a regular spherical graph in `C^{0,α}`.
The constants are uniform over all graph heights. -/
theorem exists_holder_inverse_metric_and_normal_projection_sub_le_of_c2_bound
    (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {K : Set (Vec l)} (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hsrc : K ⊆ (A.param i).source) (hα : α ≤ 1) (hα₀ : 0 < α) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ (v : SmoothNormalSection A) (η : ℝ),
      0 ≤ η → η < δ →
      (∀ q ∈ K, Function.Injective (fderiv ℝ (fun y => linkDirection v.val (A.param i y)) q)) →
      (∀ (m : Fin 3), ∀ q ∈ K,
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param i p)).val) q‖ < η) →
      ∃ (E : Fin l → Fin l → HolderSpace α K ℝ) (P : HolderSpace α K (Vec d →L[ℝ] Vec d)),
        (∀ a b (q : K), E a b q =
          (linkChartMetric (linkNormalGraphChart A v.val i) q)⁻¹ a b -
          (linkChartMetric (A.param i) q)⁻¹ a b) ∧
        (∀ q : K, P q = sphericalChartNormalProjection (linkDirection v.val (A.param i q))
          (fderiv ℝ (fun y => linkDirection v.val (A.param i y)) q) -
          sphericalChartNormalProjection (A.param i q).val (fderiv ℝ (fun y => (A.param i y).val) q)) ∧
        ‖E‖ ≤ B * η ∧ ‖P‖ ≤ B * η := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  obtain ⟨_, x₀, G₀, _, _, hx, hG, _⟩ := exists_holderReferenceChartFields A i hsphere hK hconv hsrc hα
  let J := FirstJet K α d
  let T := graphTangents x₀ G₀
  have hT₀ (c : Fin l) (q : K) : T 0 c q = linkChartVector (A.param i) c q := by
    dsimp only [T, graphTangents, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    rw [holderNormalGraphScale_zero, add_zero, add_zero, holderSphericalNormalizationFirstChartJet_apply,
      hx, hG, HolderSpace.one_apply]
    have ho : ⟪(A.param i q).val, linkChartVector (A.param i) c q⟫_ℝ = 0 :=
      A.inner_chartDerivative_radial_eq_zero hsphere (hsrc q.property) (EuclideanSpace.single c 1)
    change sphericalNormalizationFirstChartJet 1 _ _ = _
    rw [sphericalNormalizationFirstChartJet, one_smul, one_pow, one_mul, ho, zero_smul, sub_zero]
  have hpos (q : K) : (Matrix.gram ℝ (fun c => T 0 c q)).det ≠ 0 := by
    simp_rw [hT₀]
    exact (A.posDef_chartMetric (hsrc q.property)).det_pos.ne'
  let θ (z : J) := holderNormalGraphPosition x₀ z.1
  let V := graphFrame x₀ G₀
  let F := graphCoefficients x₀ G₀
  have hlow : AnalyticAt ℝ (fun z : J => z.1) 0 := analyticAt_fst
  have hθ₀ (q : K) : θ 0 q = (A.param i q).val := by
    simp [θ, holderNormalGraphPosition, hx]
  have haug₀ := gram_graphFrame_det_ne_zero (l := l) (d := d) (K := K) (α := α) (fun y => A.param i y) (θ 0) (T 0) hθ₀ hT₀ (fun q => hsphere (A.param i q))
    (fun q => ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds
      (hsrc q.property))).differentiableAt one_ne_zero) (fun q => A.regular_param i q (hsrc q.property))
  have hF : AnalyticAt ℝ F 0 := analyticAt_graphCoefficients x₀ G₀ hα₀ hpos haug₀
  obtain ⟨L, U, hU, hL⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  have hunit (q : K) : ‖x₀ q‖ = 1 := (congrArg norm (hx q)).trans (hsphere _)
  have hscale := eventually_holderNormalGraphScale_apply_eq_inv_norm x₀ hunit
  have hnear := (hlow.continuousAt.tendsto.eventually hscale).and (show ∀ᶠ z in 𝓝 (0 : J), z ∈ U from hU)
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨4 * (L : ℝ) + 1, r / 4, by positivity, by positivity, ?_⟩
  intro v η hη hηr hreg hsmall
  obtain ⟨W, D, hW, hD, hWnorm, hDnorm⟩ :=
    exists_holderFields_linkChartFirstJet_of_c2_bound i hconv hsrc hα v hη hsmall
  let z : J := (W, D)
  have hz : ‖z‖ ≤ 4 * η := max_le hWnorm hDnorm
  have hzr : z ∈ ball (0 : J) r := by
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt (by linarith only [hηr])
  obtain ⟨hscaleZ, hzU⟩ := hrsub z hzr
  have hbase : (0 : J) ∈ U := mem_of_mem_nhds hU
  let x (q : Vec l) := (A.param i q).val
  obtain ⟨hθv, hTv, hdZ⟩ := graphFrame_apply i hsphere hsrc x₀ G₀ hx hG v W D hW hD hscaleZ
  let g := linkNormalGraphChart A v.val i
  have hTz (a : Fin l) (q : K) : T z a q = linkChartVector g a q := hTv a q
  have hθz (q : K) : θ z q = (g q).val := hθv q
  have hinj (q : K) : LinearIndependent ℝ (fun c => T z c q) := by
    simp_rw [hTz]
    let f := fun y => linkDirection v.val (A.param i y)
    have h := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ f q).toLinearMap (LinearMap.ker_eq_bot.mpr (hreg q q.property))
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using! h
  have hdet := isUnit_holderChartGram_det hα₀ (T z) hinj
  have hdet₀ := isUnit_holderChartGram_det hα₀ (T 0)
    (fun q => Matrix.det_gram_ne_zero_iff_linearIndependent.mp (hpos q))
  have haugZ := gram_graphFrame_det_ne_zero (l := l) (d := d) (K := K) (α := α) g (θ z) (T z) hθz hTz
    (fun y => by
      change ‖linkDirection v.val (A.param i y)‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using
        linkDirection_mem_sphere v.val (A.param i y) (hsphere _))
    hdZ (fun q => hreg q q.property)
  have hbound : ‖F z - F 0‖ ≤ (4 * (L : ℝ) + 1) * η := by
    calc
      _ ≤ (L : ℝ) * ‖z‖ := norm_sub_zero_le_of_lipschitzOnWith hL hzU hbase
      _ ≤ (L : ℝ) * (4 * η) := mul_le_mul_of_nonneg_left hz L.coe_nonneg
      _ ≤ _ := by linarith only [hη]
  refine ⟨(F z - F 0).1, (F z - F 0).2, ?_, ?_,
    (le_max_left _ _).trans hbound, (le_max_right _ _).trans hbound⟩
  · intro a b q
    change ((holderChartGram (T z))⁻¹ a b - (holderChartGram (T 0))⁻¹ a b) q = _
    simp only [HolderSpace.sub_apply, inverseHolderMatrix_apply_eq _ hdet,
      inverseHolderMatrix_apply_eq _ hdet₀, holderChartGram_map_eval, hTz, hT₀]
    rfl
  · intro q
    change (holderChartNormalProjection (V z) - holderChartNormalProjection (V 0)) q = _
    rw [HolderSpace.sub_apply]
    apply congrArg₂ (· - ·)
    · have h := holderChartNormalProjection_augmented_apply_eq hα₀ (θ z) (T z)
        haugZ q (fderiv ℝ (fun y => (g y).val) q) (fun a => hTz a q)
      rw [hθz q] at h
      exact h
    · have h := holderChartNormalProjection_augmented_apply_eq hα₀ (θ 0) (T 0)
        haug₀ q (fderiv ℝ x q) (fun a => hT₀ a q)
      rw [hθ₀ q] at h
      exact h

/-- The change of a single inverse metric entry is bounded linearly by the
small chartwise `C²` norm. -/
theorem exists_holder_inverse_linkChartMetric_sub_le_of_c2_bound
    (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {K : Set (Vec l)} (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hsrc : K ⊆ (A.param i).source) (hα : α ≤ 1) (hα₀ : 0 < α) (a b : Fin l) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ (v : SmoothNormalSection A) (η : ℝ),
      0 ≤ η → η < δ →
      (∀ q ∈ K, Function.Injective (fderiv ℝ (fun y => linkDirection v.val (A.param i y)) q)) →
      (∀ (m : Fin 3), ∀ q ∈ K,
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param i p)).val) q‖ < η) →
      ∃ E : HolderSpace α K ℝ, (∀ q : K, E q =
        (linkChartMetric (linkNormalGraphChart A v.val i) q)⁻¹ a b -
        (linkChartMetric (A.param i) q)⁻¹ a b) ∧ ‖E‖ ≤ B * η := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_holder_inverse_metric_and_normal_projection_sub_le_of_c2_bound
    i hsphere hK hne hconv hsrc hα hα₀
  refine ⟨B, δ, hB, hδ, ?_⟩
  intro v η hη hηδ hreg hsmall
  obtain ⟨E, _, hEval, _, hE, _⟩ := h v η hη hηδ hreg hsmall
  exact ⟨E a b, hEval a b, (norm_le_pi_norm (E a) b).trans ((norm_le_pi_norm E a).trans hE)⟩

end

end Schauder.Analyticity
