import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderGeometry
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaVariationIntegral

/-! # The constant-cylinder area derivative in split coordinates -/

namespace Schauder.Analyticity

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section

variable {d n l k : ℕ} {Γ : Set (Vec d)}

theorem linkCylinderAxialDivergence_eq_trace (X : Vec d × Vec n → Vec d × Vec n)
    (x : Vec d) (y : Vec n) :
    linkCylinderAxialDivergence X x y =
      LinearMap.trace ℝ (Vec n) (fderiv ℝ (fun z : Vec n => (X (x, z)).2) y).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [linkCylinderAxialDivergence, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The transverse tangent projection of a cone over a unit spherical link,
written as a radial rank-one term and a link tangent term. -/
def linkConeTangentProjection (θ : Γ) : Vec d →L[ℝ] Vec d :=
  InnerProductSpace.rankOne ℝ θ.val θ.val + (linkTangentFiber Γ θ).starProjection

/-- In a chart for a unit spherical link, the two terms in the cone tangent
projection are the orthogonal projections onto the radial and link summands. -/
theorem linkConeTangentProjection_eq_starProjection (θ : Γ) (hUnit : ‖θ.val‖ = 1)
    (hOrth : ∀ {w}, w ∈ linkTangentFiber Γ θ → ⟪θ.val, w⟫_ℝ = 0) :
    linkConeTangentProjection θ = ((ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ).starProjection := by
  let T := linkTangentFiber Γ θ
  apply ContinuousLinearMap.ext
  intro x
  change ⟪θ.val, x⟫_ℝ • θ.val + T.starProjection x = ((ℝ ∙ θ.val) ⊔ T).starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      _, T.starProjection_apply_mem x, rfl⟩
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hRadial : ⟪x - (⟪θ.val, x⟫_ℝ • θ.val + T.starProjection x), θ.val⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hUnit, one_pow, mul_one, real_inner_comm θ.val (T.starProjection x),
        hOrth (T.starProjection_apply_mem x), add_zero, real_inner_comm θ.val x, sub_self]
    have hAngular : ⟪x - (⟪θ.val, x⟫_ℝ • θ.val + T.starProjection x), v⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, hOrth hv, mul_zero, zero_add,
        ← inner_sub_left]
      exact T.starProjection_inner_eq_zero x v hv
    rw [inner_add_right, real_inner_smul_right, hRadial, hAngular, mul_zero, zero_add]

/-- The radial and angular Parseval terms in `linkConeFirstVariation` compute
the trace of the derivative restricted to the transverse tangent directions. -/
theorem trace_comp_linkConeTangentProjection (θ : Γ) (D : Vec d →L[ℝ] Vec d) :
    LinearMap.trace ℝ (Vec d) (D.comp (linkConeTangentProjection θ)).toLinearMap =
      ⟪D θ.val, θ.val⟫_ℝ +
        ∑ j : Fin d, ⟪D (projectedTangentCoord θ j).val, (projectedTangentCoord θ j).val⟫_ℝ := by
  let P := (linkTangentFiber Γ θ).starProjection
  have hPP : P.toLinearMap ∘ₗ P.toLinearMap = P.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap
      (Submodule.starProjection_comp_starProjection_of_le (le_refl (linkTangentFiber Γ θ)))
  have hAngular : LinearMap.trace ℝ (Vec d) (D.comp P).toLinearMap =
      ∑ j : Fin d, ⟪D (projectedTangentCoord θ j).val, (projectedTangentCoord θ j).val⟫_ℝ := by
    calc
      _ = LinearMap.trace ℝ (Vec d) (D.toLinearMap ∘ₗ (P.toLinearMap ∘ₗ P.toLinearMap)) := by
        rw [hPP]
        rfl
      _ = LinearMap.trace ℝ (Vec d) (P.toLinearMap ∘ₗ (D.toLinearMap ∘ₗ P.toLinearMap)) := by
        rw [← LinearMap.comp_assoc]
        exact LinearMap.trace_comp_comm' P.toLinearMap (D.toLinearMap ∘ₗ P.toLinearMap)
      _ = _ := by
        rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
        apply Finset.sum_congr rfl
        intro j _
        simp only [EuclideanSpace.basisFun_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        change ⟪EuclideanSpace.single j 1, (linkTangentFiber Γ θ).starProjection
          (D (P (EuclideanSpace.single j 1)))⟫_ℝ = _
        rw [← Submodule.inner_starProjection_left_eq_right, real_inner_comm]
        rfl
  have hComp : (D.comp (linkConeTangentProjection θ)).toLinearMap =
      (InnerProductSpace.rankOne ℝ (D θ.val) θ.val).toLinearMap + (D.comp P).toLinearMap := by
    change (D.comp (InnerProductSpace.rankOne ℝ θ.val θ.val + P)).toLinearMap = _
    rw [ContinuousLinearMap.comp_add, InnerProductSpace.comp_rankOne]
    rfl
  rw [hComp, map_add, InnerProductSpace.trace_rankOne, real_inner_comm θ.val (D θ.val), hAngular]

/-- The first-variation trace for a product tangent projection is the
sum of the transverse cone trace and the axial divergence. -/
theorem trace_fderiv_linkCylinder_prodMap
    {X : Vec d × Vec n → Vec d × Vec n} {x : Vec d} {y : Vec n}
    (hX : DifferentiableAt ℝ X (x, y)) (P : Vec d →L[ℝ] Vec d) :
    LinearMap.trace ℝ (Vec d × Vec n) (((fderiv ℝ X (x, y)).comp
      (P.prodMap (ContinuousLinearMap.id ℝ (Vec n)))).toLinearMap) =
      LinearMap.trace ℝ (Vec d) (((fderiv ℝ (fun z : Vec d => (X (z, y)).1) x).comp P).toLinearMap) +
        linkCylinderAxialDivergence X x y := by
  haveI : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let D := fderiv ℝ X (x, y)
  let δ₁ := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  let δ₂ := ContinuousLinearMap.snd ℝ (Vec d) (Vec n)
  let I₁ := ContinuousLinearMap.inl ℝ (Vec d) (Vec n)
  let I₂ := ContinuousLinearMap.inr ℝ (Vec d) (Vec n)
  let G₁ := (D.comp I₁).comp P
  let G₂ := D.comp I₂
  have h₁ : HasFDerivAt (fun z : Vec d => (z, y)) I₁ x := hasFDerivAt_prodMk_left x y
  have h₂ : HasFDerivAt (fun z : Vec n => (x, z)) I₂ y := hasFDerivAt_prodMk_right x y
  have hD : HasFDerivAt X D (x, y) := hX.hasFDerivAt
  have hDleft : HasFDerivAt (X ∘ fun z : Vec d => (z,y)) (D.comp I₁) x := hD.comp x h₁
  have hDright : HasFDerivAt (X ∘ fun z : Vec n => (x,z)) G₂ y := hD.comp y h₂
  have hD₁ : fderiv ℝ (fun z : Vec d => (X (z, y)).1) x = δ₁.comp (D.comp I₁) :=
    (δ₁.hasFDerivAt.comp x hDleft).fderiv
  have hD₂ : fderiv ℝ (fun z : Vec n => (X (x, z)).2) y = δ₂.comp G₂ :=
    (δ₂.hasFDerivAt.comp y hDright).fderiv
  have hComp : (D.comp (P.prodMap (ContinuousLinearMap.id ℝ (Vec n)))).toLinearMap =
      G₁.toLinearMap ∘ₗ δ₁.toLinearMap + G₂.toLinearMap ∘ₗ δ₂.toLinearMap := by
    apply LinearMap.ext
    intro p
    change D (P p.1, p.2) = D (P p.1, 0) + D (0, p.2)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hComp, map_add, LinearMap.trace_comp_comm' δ₁.toLinearMap G₁.toLinearMap,
    LinearMap.trace_comp_comm' δ₂.toLinearMap G₂.toLinearMap,
    linkCylinderAxialDivergence_eq_trace, hD₁, hD₂]
  rfl

/-- Tangential divergence of an ambient test at a translated cone point,
in the radial, angular, and axial directions. -/
def linkCylinderPointDivergence (a : Vec d) (X : Vec d × Vec n → Vec d × Vec n)
    (θ : Γ) (p : Point n) : ℝ :=
  let DX := fderiv ℝ (fun z : Vec d => (X (a + z, p.2)).1) (p.1 • θ.val)
  ⟪DX θ.val, θ.val⟫_ℝ +
    (∑ j : Fin d, ⟪DX (projectedTangentCoord θ j).val, (projectedTangentCoord θ j).val⟫_ℝ) +
    linkCylinderAxialDivergence X (a + p.1 • θ.val) p.2

/-- At a point of the translated cone, the radial and link terms of the
transverse slice together with the axial divergence give the full trace. -/
theorem trace_fderiv_linkCylinder
    {X : Vec d × Vec n → Vec d × Vec n} (a : Vec d) (r : ℝ) (θ : Γ) (y : Vec n)
    (hX : DifferentiableAt ℝ X (a + r • θ.val, y)) :
    LinearMap.trace ℝ (Vec d × Vec n)
      (((fderiv ℝ X (a + r • θ.val, y)).comp
        ((linkConeTangentProjection θ).prodMap (ContinuousLinearMap.id ℝ (Vec n)))).toLinearMap) =
      linkCylinderPointDivergence a X θ (r, y) := by
  unfold linkCylinderPointDivergence
  dsimp only
  have hShift := fderiv_comp_add_left (𝕜 := ℝ) (f := fun z : Vec d => (X (z,y)).1)
    (x := r • θ.val) a
  rw [trace_fderiv_linkCylinder_prodMap hX, trace_comp_linkConeTangentProjection, hShift]

/-- The split tangential divergence is continuous when the tangent
projection of the compact link varies continuously. -/
theorem continuous_linkCylinderPointDivergence (a : Vec d) (X : Vec d × Vec n → Vec d × Vec n)
    (hX : ContDiff ℝ 1 X)
    (hTan : Continuous fun θ : Γ => (linkTangentFiber Γ θ).starProjection) :
    Continuous fun z : Point n × Γ => linkCylinderPointDivergence a X z.2 z.1 := by
  let Y := Vec d × Vec n
  let f (z : Point n × Γ) : Y := (a + z.1.1 • z.2.val, z.1.2)
  let R : Vec d →L[ℝ] Vec d →L[ℝ] Vec d →L[ℝ] Vec d := InnerProductSpace.rankOne ℝ
  let P (z : Point n × Γ) : Y →L[ℝ] Y :=
    (linkConeTangentProjection z.2).prodMap (ContinuousLinearMap.id ℝ (Vec n))
  have hf : Continuous f := (continuous_const.add (continuous_fst.fst.smul
    (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst.snd
  have hRank : Continuous (fun θ : Γ => R θ.val θ.val) :=
    (R.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val
  have hCone : Continuous (fun θ : Γ => linkConeTangentProjection θ) := hRank.add hTan
  have hP : Continuous P := by
    change Continuous (fun z : Point n × Γ => ContinuousLinearMap.prodMapL ℝ (Vec d) (Vec d)
      (Vec n) (Vec n) (linkConeTangentProjection z.2, ContinuousLinearMap.id ℝ (Vec n)))
    exact (ContinuousLinearMap.prodMapL ℝ (Vec d) (Vec d) (Vec n) (Vec n)).continuous.comp
      ((hCone.comp continuous_snd).prodMk continuous_const)
  haveI : ContinuousSMul ℝ Y := Prod.continuousSMul
  haveI : T2Space Y := Prod.t2Space
  let B : Module.Basis (Fin d ⊕ Fin n) ℝ Y :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L (z : Point n × Γ) : Y →L[ℝ] Y := (fderiv ℝ X (f z)).comp (P z)
  have hL : Continuous L := ((hX.continuous_fderiv (by simp)).comp hf).clm_comp hP
  have hTrace : Continuous fun z : Point n × Γ => ∑ i, (B.coord i) (L z (B i)) :=
    continuous_finsetSum _ fun i _ => (B.coord i).continuous_of_finiteDimensional.comp
      (hL.clm_apply continuous_const)
  apply hTrace.congr
  intro z
  change (∑ i, B.coord i (L z (B i))) = _
  rw [← show LinearMap.trace ℝ Y (L z).toLinearMap = ∑ i, B.coord i (L z (B i)) by
    rw [LinearMap.trace_eq_matrix_trace ℝ B]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
      ContinuousLinearMap.coe_coe]]
  exact trace_fderiv_linkCylinder a z.1.1 z.2 z.1.2 (hX.differentiable one_ne_zero (f z))

/-- The split tangential divergence is supported over a bounded base set
when the ambient variation is compactly supported and the link is compact. -/
theorem hasCompactSupport_linkCylinderPointDivergence [CompactSpace Γ]
    (a : Vec d) (X : Vec d × Vec n → Vec d × Vec n)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    HasCompactSupport fun z : Point n × Γ => linkCylinderPointDivergence a X z.2 z.1 := by
  let Y := Vec d × Vec n
  let translate (u : Y) : Y := (u.1 - a, u.2)
  have hMap : Continuous translate := (continuous_fst.sub continuous_const).prodMk continuous_snd
  obtain ⟨C, hC⟩ := (hc.image hMap).isBounded.subset_closedBall (0 : Y)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Point n) C).prod (isCompact_univ (X := Γ)))
  intro z hz
  let u : Y := (a + z.1.1 • z.2.val, z.1.2)
  have hu : u ∈ tsupport X := by
    by_contra hu
    apply hz
    change linkCylinderPointDivergence a X z.2 z.1 = 0
    rw [← trace_fderiv_linkCylinder a z.1.1 z.2 z.1.2 (hX.differentiable one_ne_zero u)]
    change LinearMap.trace ℝ Y (((fderiv ℝ X u).comp
      ((linkConeTangentProjection z.2).prodMap (ContinuousLinearMap.id ℝ (Vec n)))).toLinearMap) = 0
    simp only [fderiv_of_notMem_tsupport ℝ hu, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hb : ‖translate u‖ ≤ C := mem_closedBall_zero_iff.mp (hC ⟨u, hu, rfl⟩)
  change ‖(a + z.1.1 • z.2.val - a, z.1.2)‖ ≤ C at hb
  rw [add_sub_cancel_left, Prod.norm_def, norm_smul, hsphere z.2, mul_one] at hb
  exact ⟨mem_closedBall_zero_iff.mpr hb, mem_univ _⟩

variable {A : LinkAtlas l Γ} {E : Type*}

private theorem differentiableAt_simonConstantCylinderChart
    (v : E → NormalSection Γ) (hk : k = l + 1) (i : Fin A.count) (a : Vec d) (b : E)
    (z : Vec (k+n)) (hΘ : DifferentiableAt ℝ (fun x => linkDirection (v b) (A.param i x))
      (simonEuclideanChartCoords n hk z).2) :
    DifferentiableAt ℝ (simonConstantCylinderChart (A := A) v hk i a b) z := by
  let T := simonEuclideanChartCoords n hk
  let B := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let radial := (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp B
  let axial := (ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp B
  let angular := (ContinuousLinearMap.snd ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let Θ := fun x : Vec l => linkDirection (v b) (A.param i x)
  have hA : DifferentiableAt ℝ Θ (angular z) := hΘ
  have hD : DifferentiableAt ℝ (Θ ∘ angular) z := hA.comp z angular.differentiableAt
  have hR : DifferentiableAt ℝ (⇑radial) z := radial.differentiableAt
  have hY : DifferentiableAt ℝ (⇑axial) z := axial.differentiableAt
  have hPair : DifferentiableAt ℝ (fun z => (a + radial z • Θ (angular z),axial z)) z :=
    ((hR.smul hD).const_add a).prodMk hY
  have h : DifferentiableAt ℝ ((splitCoords d n).symm ∘
      fun z => (a + radial z • Θ (angular z),axial z)) z :=
    (splitCoords d n).symm.toContinuousLinearMap.differentiableAt.comp z hPair
  have hShow : simonConstantCylinderChart (A := A) v hk i a b =
      (splitCoords d n).symm ∘ fun z => (a + radial z • Θ (angular z),axial z) := by
    funext z
    simp only [simonConstantCylinderChart, simonSlicePoint_zero_constGauge, Function.comp_apply]
    rfl
  rw [hShow]
  exact h

private theorem linkTangentFiber_deformedChart_eq_range
    (v : NormalSection Γ) {i : Fin A.count} {x : Vec l}
    (hx : x ∈ (A.param i).source) (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hΘ : ContDiffAt ℝ 2 (fun q => linkDirection v (A.param i q)) x)
    (hReg : Function.Injective (fderiv ℝ (fun q => linkDirection v (A.param i q)) x)) :
    linkTangentFiber (range (linkDirection v)) (linkNormalGraphPoint v (A.param i x)) =
      (fderiv ℝ (fun q => linkDirection v (A.param i q)) x).range := by
  let e := (A.param i).trans hEmbed.toHomeomorph.toOpenPartialHomeomorph
  have heSource : x ∈ e.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, mem_univ _⟩
  have he (q : Vec l) : e q = linkNormalGraphPoint v (A.param i q) := by
    apply Subtype.ext
    rfl
  have heC2 : ContDiffAt ℝ 2 (fun q => (e q).val) x := by
    simpa only [he, linkNormalGraphPoint] using hΘ
  have heReg : Function.Injective (fderiv ℝ (fun q => (e q).val) x) := by
    simpa only [he, linkNormalGraphPoint] using hReg
  simpa only [he, linkNormalGraphPoint] using linkTangentFiber_eq_range_of_regularChart e heSource heC2 heReg

private theorem inner_eq_zero_of_norm_eq_one {f : Vec l → Vec d} {x : Vec l}
    (hf : DifferentiableAt ℝ f x) (hUnit : ∀ y, ‖f y‖ = 1) (v : Vec l) :
    ⟪f x, fderiv ℝ f x v⟫_ℝ = 0 := by
  have hconst : (fun q => ‖f q‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext q
    rw [hUnit, one_pow]
  have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L v) (hf.hasFDerivAt.norm_sq).fderiv
  have hzero : fderiv ℝ (fun _ : Vec l => (1 : ℝ)) x = 0 :=
    (hasFDerivAt_const (x := x) (1 : ℝ)).fderiv
  rw [hconst, hzero, zero_apply, two_nsmul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  linarith only [h]

/-- In split coordinates the tangent projection of the exact cylinder
projects the transverse coordinate onto the cone tangent and fixes the spine. -/
theorem starProjection_fderiv_simonConstantCylinderChart
    (v : E → NormalSection Γ) (hk : k = l + 1) (i : Fin A.count) (a : Vec d) (b : E)
    (z : Vec (k+n)) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hr : 0 < (simonEuclideanChartCoords n hk z).1.1)
    (hx : (simonEuclideanChartCoords n hk z).2 ∈ (A.param i).source)
    (hEmbed : Topology.IsEmbedding (linkDirection (v b)))
    (hΘ : ContDiffAt ℝ 2 (fun q => linkDirection (v b) (A.param i q))
      (simonEuclideanChartCoords n hk z).2)
    (hReg : Function.Injective (fderiv ℝ (fun q => linkDirection (v b) (A.param i q))
      (simonEuclideanChartCoords n hk z).2)) (u : Vec d × Vec n) :
    let θ := linkNormalGraphPoint (v b) (A.param i (simonEuclideanChartCoords n hk z).2)
    let D := fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z
    D.range.starProjection ((splitCoords d n).symm u) =
      (splitCoords d n).symm (linkConeTangentProjection θ u.1, u.2) := by
  intro θ D
  let e := splitCoords d n
  let T := simonEuclideanChartCoords n hk
  let x := (T z).2
  let r := (T z).1.1
  let Θ := fun y => linkDirection (v b) (A.param i y)
  let L := fderiv ℝ Θ x
  let P := linkTangentFiber (range (linkDirection (v b))) θ
  let W := (ℝ ∙ θ.val) ⊔ P
  have hP : P = L.range := linkTangentFiber_deformedChart_eq_range (v b) hx hEmbed hΘ hReg
  have hDiff : DifferentiableAt ℝ Θ x := hΘ.differentiableAt (by norm_num)
  have hUnit (y : Vec l) : ‖Θ y‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere (v b) (A.param i y) (hsphere (A.param i y))
  have hOrth {w : Vec d} (hw : w ∈ P) : ⟪θ.val,w⟫_ℝ = 0 := by
    rw [hP] at hw
    obtain ⟨v, rfl⟩ := hw
    exact inner_eq_zero_of_norm_eq_one hDiff hUnit v
  have hProjection : linkConeTangentProjection θ = W.starProjection :=
    linkConeTangentProjection_eq_starProjection θ (hUnit x) hOrth
  have hD (w : Vec (k+n)) : D w =
      e.symm ((T w).1.1 • θ.val + r • L (T w).2, (T w).1.2) :=
    fderiv_simonConstantCylinderChart_apply (A := A) v hk i a b z w hDiff
  have hrInv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hRange (w : Vec d × Vec n) : e.symm w ∈ D.range ↔ w.1 ∈ W := by
    constructor
    · rintro ⟨s, hs⟩
      change D s = e.symm w at hs
      rw [hD] at hs
      have hw := congrArg Prod.fst (e.symm.injective hs)
      rw [← hw]
      exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
        _, P.smul_mem r (hP ▸ ⟨(T s).2, rfl⟩), rfl⟩
    · intro hw
      obtain ⟨s, hs, w', hw', hadd⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
      rw [hP] at hw'
      obtain ⟨v, rfl⟩ := hw'
      refine ⟨T.symm ((c,w.2), r⁻¹ • v), ?_⟩
      change D (T.symm ((c,w.2), r⁻¹ • v)) = e.symm w
      rw [hD, T.apply_symm_apply]
      apply congrArg e.symm
      apply Prod.ext
      · change c • θ.val + r • L (r⁻¹ • v) = w.1
        rw [map_smul, smul_smul, hrInv, one_smul]
        exact hadd
      · rfl
  change D.range.starProjection (e.symm u) = e.symm (linkConeTangentProjection θ u.1, u.2)
  rw [hProjection]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (hRange _).mpr (W.starProjection_apply_mem u.1)
  · intro w hw
    let w' := e w
    have hw' : w'.1 ∈ W := (hRange w').mp (by simpa only [w', e.symm_apply_apply] using hw)
    have hew : w = e.symm w' := (e.symm_apply_apply w).symm
    rw [hew, ← map_sub, inner_splitCoords_symm]
    change ⟪u.1 - W.starProjection u.1,w'.1⟫_ℝ + ⟪u.2 - u.2,w'.2⟫_ℝ = 0
    rw [W.starProjection_inner_eq_zero u.1 _ hw', sub_self, inner_zero_left, add_zero]

section Density

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The area derivative under an ambient test is the split-cylinder
first-variation density, evaluated on the physical chart. -/
theorem fderiv_regularChartJacobian_simonConstantCylinderChart
    (v : E → NormalSection Γ) (hk : k = l + 1) (i : Fin A.count) (a : Vec d) (b : E)
    (z : Vec (k+n)) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hr : 0 < (simonEuclideanChartCoords n hk z).1.1)
    (hx : (simonEuclideanChartCoords n hk z).2 ∈ (A.param i).source)
    (hEmbed : Topology.IsEmbedding (linkDirection (v b)))
    (hΘ : ContDiffAt ℝ 2 (fun q => linkDirection (v b) (A.param i q))
      (simonEuclideanChartCoords n hk z).2)
    (hReg : Function.Injective (fderiv ℝ (fun q => linkDirection (v b) (A.param i q))
      (simonEuclideanChartCoords n hk z).2))
    (X : Vec d × Vec n → Vec d × Vec n) (V : Vec (k+n) → Vec (d+n))
    (hX : DifferentiableAt ℝ X ((splitCoords d n) (simonConstantCylinderChart (A := A) v hk i a b z)))
    (hV : (splitCoords d n).symm ∘ X ∘ splitCoords d n ∘ simonConstantCylinderChart (A := A) v hk i a b
      =ᶠ[𝓝 z] V) :
    let p := (simonEuclideanChartCoords n hk z).1
    let x := (simonEuclideanChartCoords n hk z).2
    let θ := linkNormalGraphPoint (v b) (A.param i x)
    fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
      (fderiv ℝ V z) =
      p.1^l * regularChartJacobian (fderiv ℝ (fun q => linkDirection (v b) (A.param i q)) x) *
        linkCylinderPointDivergence a X θ p := by
  intro p x θ
  haveI : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let e := splitCoords d n
  let f : Vec (k+n) → Vec (d+n) := simonConstantCylinderChart (A := A) v hk i a b
  let Y : Vec (d+n) → Vec (d+n) := e.symm ∘ X ∘ e
  let D := fderiv ℝ f z
  let P := (linkConeTangentProjection θ).prodMap (ContinuousLinearMap.id ℝ (Vec n))
  have hDiff : DifferentiableAt ℝ (fun q => linkDirection (v b) (A.param i q)) x :=
    hΘ.differentiableAt (by norm_num)
  have hf : DifferentiableAt ℝ f z := differentiableAt_simonConstantCylinderChart v hk i a b z hDiff
  have hi : Function.Injective D := injective_fderiv_simonConstantCylinderChart v hsphere hk i a b z hr hDiff hReg
  have hY₁ : HasFDerivAt (X ∘ e) ((fderiv ℝ X (e (f z))).comp e.toContinuousLinearMap) (f z) :=
    hX.hasFDerivAt.comp (f z) e.toContinuousLinearMap.hasFDerivAt
  have hY : HasFDerivAt Y (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ X (e (f z))).comp e.toContinuousLinearMap)) (f z) :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp (f z) hY₁
  have hV' : Y ∘ f =ᶠ[𝓝 z] V := hV
  have hVar : fderiv ℝ regularChartJacobian D (fderiv ℝ V z) =
      regularChartJacobian D * LinearMap.trace ℝ (Vec (d+n))
        (((fderiv ℝ Y (f z)).comp D.range.starProjection).toLinearMap) := by
    rw [← hV'.fderiv_eq]
    exact (hasDerivAt_regularChartJacobian_variation f (Y ∘ f) hf
      (hY.differentiableAt.comp z hf) hi).unique
      (hasDerivAt_regularImmersionJacobian_ambientVariation hf hi Y hY.differentiableAt)
  have hProject (w : Vec d × Vec n) : D.range.starProjection (e.symm w) = e.symm (P w) :=
    starProjection_fderiv_simonConstantCylinderChart v hk i a b z hsphere hr hx hEmbed hΘ hReg w
  have hConj : ((fderiv ℝ Y (f z)).comp D.range.starProjection).toLinearMap =
      e.symm.toLinearEquiv.conj (((fderiv ℝ X (e (f z))).comp P).toLinearMap) := by
    apply LinearMap.ext
    intro w
    have hp := hProject (e w)
    rw [e.symm_apply_apply] at hp
    rw [hY.fderiv, LinearEquiv.conj_apply]
    change e.symm ((fderiv ℝ X (e (f z))) (e (D.range.starProjection w))) =
      e.symm ((fderiv ℝ X (e (f z))) (P (e w)))
    rw [hp, e.apply_symm_apply]
  have hPoint : e (f z) = (a + p.1 • θ.val, p.2) := by
    change e (e.symm (simonSlicePoint v (fun _ => 0) (fun _ => (a,b)) p (A.param i x))) = _
    simp only [e.apply_symm_apply, simonSlicePoint_zero_constGauge, θ, linkNormalGraphPoint]
  change fderiv ℝ regularChartJacobian D (fderiv ℝ V z) = _
  rw [hVar, hConj, LinearMap.trace_conj', hPoint]
  rw [trace_fderiv_linkCylinder a p.1 θ p.2 (hPoint ▸ hX)]
  change regularChartJacobian (fderiv ℝ f z) * linkCylinderPointDivergence a X θ p = _
  rw [regularChartJacobian_simonConstantCylinderChart v hsphere hk i a b z hr hDiff]

end Density

end
end Schauder.Analyticity
