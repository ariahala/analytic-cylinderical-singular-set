import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneSourceEquation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderLinkAtlas
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactTestDisplacement
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneLabelGradientParity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSecondVariation

/-! # Constant minimal cylinders produce zero degree-one forcing -/

namespace Schauder.Analyticity

open Filter Matrix MeasureTheory Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 110000
set_option cleanup.letToHave false

open private hasDerivAt_spaceSlice_fderiv from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
open private contDiffOn_labelPartial from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

open private inner_radius_fderiv_of_unit from Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneLabelGradientParity

/-- At a constant minimal label the area value coefficient is the spherical
first variation on the deformed angular chart, with the physical radial weight. -/
theorem HasSimonGaugeModelGeometry.degreeOneValueChartCoefficient_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hv : v β = u.val)
    (w : linkDegreeOneSubspace A k) (X : range (linkDirection u.val) → Vec d)
    (hX : ∀ θ : Γ, X (hu.1.toHomeomorph θ) = fderiv ℝ (fun b => linkDirection (v b) θ) β w)
    (p : Point n) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    let B := deformedLinkAtlas A u hu
    simonPhysicalAmplitudeChartCoefficient A v hk (fun _ => a) (fun _ => β) 0 0 w 0 0 i p x =
      p.1 ^ (k - 1) * (Real.sqrt (linkChartMetric (B.param i) x).det *
        modelLinkFrameAccelerationTrace B X i x) := by
  intro B
  let e := B.param i
  have hxe : x ∈ e.source := (deformedLinkAtlas_source A u hu i).symm ▸ hx
  let g (z : linkDegreeOneSubspace A k × Vec l) := linkDirection (v z.1) (A.param i z.2)
  have hgOn : ContDiffOn ℝ ∞ g (U ×ˢ (A.param i).source) := by
    obtain ⟨_, _, _, hgeom⟩ := hg
    exact hgeom.2.1 i
  let f (z : ℝ × Vec l) := linkDirection (v (β + z.1 • w)) (A.param i z.2)
  have hf : ContDiffAt ℝ 2 f (0, x) := by
    let P (z : ℝ × Vec l) := (β + z.1 • w, z.2)
    have hP : ContDiff ℝ 2 P := by dsimp [P]; fun_prop
    have hdom : U ×ˢ (A.param i).source ∈ 𝓝 (β, x) :=
      (hU.prod (A.param i).open_source).mem_nhds ⟨hβ, hx⟩
    have hf' : ContDiffAt ℝ 2 g (P (0, x)) := by
      have hP₀ : P (0, x) = (β, x) := by simp [P]
      rw [hP₀]
      exact (hgOn.contDiffAt hdom).of_le (by simp)
    exact hf'.comp (0, x) hP.contDiffAt
  have hcurve : HasDerivAt (fun t : ℝ => β + t • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add β
  have hvel : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f (t, y)) (X (e y)) 0 := by
    filter_upwards [(A.param i).open_source.mem_nhds hx] with y hy
    have hgAt : ContDiffAt ℝ ∞ g (β, y) :=
      hgOn.contDiffAt ((hU.prod (A.param i).open_source).mem_nhds ⟨hβ, hy⟩)
    have hprod : DifferentiableAt ℝ (fun b : linkDegreeOneSubspace A k => (b, y)) β :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    have hdg : DifferentiableAt ℝ g (β, y) := hgAt.differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (g ∘ fun b : linkDegreeOneSubspace A k => (b, y)) β :=
      hdg.comp β hprod
    change HasDerivAt (fun t : ℝ => linkDirection (v (β + t • w)) (A.param i y))
      (X (hu.1.toHomeomorph (A.param i y))) 0
    rw [hX]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
  have hf₀ : (fun y => f (0, y)) = fun y => (e y).val := by
    funext y
    change linkDirection (v (β + (0 : ℝ) • w)) (A.param i y) = _
    rw [zero_smul, add_zero, hv]
    rfl
  let F (t : ℝ) (j : Fin l) := chartPartial j (fun y => f (t, y)) x
  let L (j : Fin l) := linkChartVector e j x
  let W (j : Fin l) := chartPartial j (X ∘ e) x
  have hF (j : Fin l) : HasDerivAt (fun t => F t j) (W j) 0 :=
    hasDerivAt_spaceSlice_fderiv hf hvel (EuclideanSpace.single j 1)
  have hF₀ (j : Fin l) : F 0 j = L j := by simp only [F, L, hf₀, linkChartVector]
  let C : Matrix (Fin l) (Fin l) ℝ := fun j s => ⟪L j, W s⟫_ℝ + ⟪W j, L s⟫_ℝ
  have hG (j s : Fin l) : HasDerivAt (fun t => (gram ℝ (F t)) j s) (C j s) 0 := by
    simpa only [gram_apply, hF₀, C] using! (hF j).inner ℝ (hF s)
  have hG₀ : gram ℝ (F 0) = linkChartMetric e x := by
    ext j s
    simp only [gram_apply, hF₀, linkChartMetric, L]
  let ν := Real.sqrt (linkChartMetric e x).det
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  have hν : 0 < ν := Real.sqrt_pos.mpr (B.posDef_chartMetric hxe).det_pos
  have hμ : 0 < μ := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have hraw := hasDerivAt_sqrt_det_of_entries hG (hG₀.symm ▸ (B.posDef_chartMetric hxe).det_pos)
  rw [hG₀] at hraw
  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β, 0, 0, 0, 0, 0)
  let Y : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (w, 0, 0, 0, 0, 0)
  let area := simonAreaFirstJetDensity (n := n) A v hk i x
  have harea (t : ℝ) : area (J + t • Y) = Real.sqrt (gram ℝ (F t)).det / μ := by
    have hslots : J + t • Y = (β + t • w, 0, 0, 0, 0, 0) := by
      have hb : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
        apply ContinuousLinearMap.ext
        intro q
        change t • (0 : Vec d) = 0
        exact smul_zero t
      have hw : t • (0 : Vec l →L[ℝ] Vec d) = 0 := by
        apply ContinuousLinearMap.ext
        intro q
        change t • (0 : Vec d) = 0
        exact smul_zero t
      simp only [J, Y, Prod.smul_mk, Prod.mk_add_mk, smul_zero, hb, hw, zero_add]
    rw [hslots]
    change simonSliceEuclideanJetDensity A v hk i x (β + t • w)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / μ = _
    rw [simonSliceEuclideanJetDensity_constantLabel hs]
    rfl
  have hpos : 0 < area J := by
    change 0 < simonSliceEuclideanJetDensity A v hk i x β
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / μ
    rw [simonSliceEuclideanJetDensity_constantLabel hs, hv]
    exact div_pos hν hμ
  have hd := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hβ hpos).differentiableAt
    (by simp)
  have hray := hasDerivAt_areaJet_ray hd Y
  rw [funext harea] at hray
  have hslope := hray.unique (hraw.div_const μ)
  have hJet : simonPhysicalFieldJet A (fun _ : Point n => a) (fun _ => β) 0 p i x = J := by
    simp [J, simonPhysicalFieldJet]
    apply ContinuousLinearMap.ext
    intro z
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero _
  have hValue : simonAmplitudeValueJet A w (0 : C(Γ, Vec d)) p i x = Y := by
    simp [Y, simonAmplitudeValueJet]
    apply ContinuousLinearMap.ext
    intro z
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero _
  simp only [simonPhysicalAmplitudeChartCoefficient, hJet, Fin.cases_zero, hValue]
  change (p.1 ^ (k - 1) * μ) * fderiv ℝ area J Y = _
  rw [hslope]
  change (p.1 ^ (k - 1) * μ) * (ν * ((linkChartMetric e x)⁻¹ * C).trace / 2 / μ) =
    p.1 ^ (k - 1) * (ν * (((linkChartMetric e x)⁻¹ * C).trace / 2))
  field_simp [hμ.ne']

open private momentCoverAtlas embeddedLinkAtlas embeddedLinkAtlas_integrationCell integral_eq_link_chart_sum
  from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private contMDiff_testField_of_chart from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactTestDisplacement
open private linkMeanCurvatureTrace_zero_other_atlas
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer

private def deformedLinkCoverAtlas (D : AnnularChartCover A) (u : SmoothNormalSection A)
    (hu : isMinimalLinkGraph A u) : LinkAtlas l (range (linkDirection u.val)) := by
  let M := momentCoverAtlas D
  let B := deformedLinkAtlas A u hu
  refine embeddedLinkAtlas M (linkDirection u.val) hu.1 ?_ ?_
  · intro j m
    exact (B.smooth_param (D.index j) m).mono fun _ hx =>
      (deformedLinkAtlas_source A u hu (D.index j)).symm ▸ hx.1
  · intro j x hx
    exact hu.2.1 (D.index j) x hx.1

private theorem deformedLinkCoverAtlas_integrationCell (D : AnnularChartCover A)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (j : Fin D.count) :
    (deformedLinkCoverAtlas D u hu).integrationCell j = simonPrecompactAngularCell D j := by
  unfold deformedLinkCoverAtlas
  exact embeddedLinkAtlas_integrationCell (momentCoverAtlas D) (linkDirection u.val) hu.1 _ _ j

private theorem contMDiff_deformedLinkCoverAtlas (D : AnnularChartCover A)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u)
    (X : range (linkDirection u.val) → Vec d)
    (hX : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ 1 (fun y => X ((deformedLinkAtlas A u hu).param i y)) x) :
    letI := (deformedLinkCoverAtlas D u hu).chartedSpace
    ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 1 X := by
  apply contMDiff_testField_of_chart (A := deformedLinkCoverAtlas D u hu) X
  intro j x hx
  exact hX (D.index j) x hx.1.1

/-- In the cells of any precompact angular cover, the integrated angular
Gram variation of a minimal link is its dimension times the radial moment. -/
theorem sum_angularTrace_constantMinimalLink
    (D : AnnularChartCover A) (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u)
    (X : range (linkDirection u.val) → Vec d)
    (hX : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ 1 (fun y => X ((deformedLinkAtlas A u hu).param i y)) x) :
    (∑ j, ∫ x in simonPrecompactAngularCell D j,
      Real.sqrt (linkChartMetric ((deformedLinkAtlas A u hu).param (D.index j)) x).det *
        modelLinkFrameAccelerationTrace (deformedLinkAtlas A u hu) X (D.index j) x) =
      (l : ℝ) * ∫ θ, ⟪θ.val, X θ⟫_ℝ ∂(deformedLinkAtlas A u hu).riemannianVolume := by
  let B := deformedLinkAtlas A u hu
  let G := deformedLinkCoverAtlas D u hu
  have hs : ∀ θ : range (linkDirection u.val), ‖θ.val‖ = 1 :=
    fun θ => mem_sphere_zero_iff_norm.mp (hu.2.2.choose_spec.1.2.1 θ.property)
  let C := hu.2.2.choose
  have hC : is_minimal_spherical_link C := hu.2.2.choose_spec.1
  have hG : is_minimal_spherical_link G :=
    ⟨hC.1, hC.2.1, linkMeanCurvatureTrace_zero_other_atlas C G hC⟩
  have h := modelLink_integral_frame_acceleration G hG hs X (contMDiff_deformedLinkCoverAtlas D u hu X hX)
  rw [G.riemannianVolume_eq_for_other_atlas B] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x in simonPrecompactAngularCell D j, _) = (∫ x in G.integrationCell j, _)
  rw [deformedLinkCoverAtlas_integrationCell D u hu j]
  rfl

/-- The same deformed precompact cells compute the intrinsic radial moment. -/
theorem sum_innerRadial_constantMinimalLink
    (D : AnnularChartCover A) (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u)
    (X : range (linkDirection u.val) → Vec d)
    (hX : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ 1 (fun y => X ((deformedLinkAtlas A u hu).param i y)) x) :
    let B := deformedLinkAtlas A u hu
    (∑ j, ∫ x in simonPrecompactAngularCell D j,
      Real.sqrt (linkChartMetric (B.param (D.index j)) x).det *
        ⟪(B.param (D.index j) x).val, X (B.param (D.index j) x)⟫_ℝ) =
      ∫ θ, ⟪θ.val, X θ⟫_ℝ ∂B.riemannianVolume := by
  intro B
  let G := deformedLinkCoverAtlas D u hu
  let _ := G.chartedSpace
  let f (θ : range (linkDirection u.val)) := ⟪θ.val, X θ⟫_ℝ
  have hf : Continuous f :=
    continuous_subtype_val.inner (contMDiff_deformedLinkCoverAtlas D u hu X hX).continuous
  rw [B.riemannianVolume_eq_for_other_atlas G, integral_eq_link_chart_sum G f hf]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x in simonPrecompactAngularCell D j, _) = (∫ x in G.integrationCell j, _)
  rw [deformedLinkCoverAtlas_integrationCell D u hu j]
  simp only [f, mul_comm]
  rfl

/-- The angular Gram variation of a spherical tangent direction at a
constant minimal link integrates to zero on any precompact angular cover. -/
theorem sum_degreeOneAngularTrace_constantMinimalLink
    (D : AnnularChartCover A) (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u)
    (X : range (linkDirection u.val) → Vec d)
    (hX : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ 1 (fun y => X ((deformedLinkAtlas A u hu).param i y)) x)
    (hTangent : ∀ θ, ⟪θ.val, X θ⟫_ℝ = 0) :
    (∑ j, ∫ x in simonPrecompactAngularCell D j,
      Real.sqrt (linkChartMetric ((deformedLinkAtlas A u hu).param (D.index j)) x).det *
        modelLinkFrameAccelerationTrace (deformedLinkAtlas A u hu) X (D.index j) x) = 0 := by
  rw [sum_angularTrace_constantMinimalLink D u hu X hX]
  simp only [hTangent, integral_zero, mul_zero]

/-- The degree-one flux on a translated constant cylinder is zero in every
chart. The independent label-gradient variation of the area density is even. -/
theorem simonPhysicalAmplitudeChartCoefficient_degreeOneFlux_constantCylinder
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Vec d) (β w : linkDegreeOneSubspace A k) (j : Fin (n+1)) (p : Point n)
    (i : Fin A.count) (x : Vec l) :
    simonPhysicalAmplitudeChartCoefficient A v hk (fun _ => a) (fun _ => β) 0 0 w 0
      j.succ i p x = 0 := by
  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β,0,0,0,0,0)
  let T := p.1 • (simonBaseCoordinate n j).smulRight w
  let I : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (0,0,T,0,0,0)
  let F := simonAreaFirstJetDensity (n := n) A v hk i x
  have hJ : simonPhysicalFieldJet A (fun _ : Point n => a) (fun _ => β) 0 p i x = J := by
    simp [simonPhysicalFieldJet,J]
    apply ContinuousLinearMap.ext
    intro y
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero p.1⁻¹
  have hF : fderiv ℝ F J I = 0 := by
    by_cases h : DifferentiableAt ℝ F J
    · have hRay (t : ℝ) :
          F (J + t • I) =
            simonSliceEuclideanJetDensity A v hk i x β 0 (t • T) 0 0 0 /
              Real.sqrt (linkChartMetric (A.param i) x).det := by
        have hb : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
          apply ContinuousLinearMap.ext
          intro q
          exact smul_zero t
        have hw : t • (0 : Vec l →L[ℝ] Vec d) = 0 := by
          apply ContinuousLinearMap.ext
          intro q
          exact smul_zero t
        simp only [F,J,I,simonAreaFirstJetDensity,Prod.smul_mk,Prod.mk_add_mk,
          smul_zero,hb,hw,add_zero,zero_add]
      calc
        _ = deriv (fun t : ℝ => F (J + t • I)) 0 := (hasDerivAt_areaJet_ray h I).deriv.symm
        _ = _ := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext hRay)
        _ = 0 := deriv_simonSliceRelativeLabelGradient_zero A hs v hk i x β T
    · exact congrArg (fun L => L I) (fderiv_zero_of_not_differentiableAt h)
  simp only [simonPhysicalAmplitudeChartCoefficient,hJ,Fin.cases_succ,simonAmplitudeGradientJet,
    ContinuousMap.zero_apply,ContinuousLinearMap.smulRight_zero]
  change (p.1 ^ (k - 1) * _) * fderiv ℝ F J I = 0
  rw [hF,mul_zero]


/-- Both the tested value and gradient coefficients vanish on a translated
constant minimal cylinder, for the prescribed angular cover. -/
theorem HasSimonGaugeModelGeometry.degreeOneCoefficient_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hv : v β = u.val)
    (w : linkDegreeOneSubspace A k) (c : Fin ((n + 1) + 1)) (p : Point n) :
    simonPhysicalAmplitudeCoefficient A D v hk (fun _ => a) (fun _ => β) 0 0 w 0 c p = 0 := by
  cases c using Fin.cases with
  | zero =>
    let B := deformedLinkAtlas A u hu
    let W (θ : Γ) := fderiv ℝ (fun b => linkDirection (v b) θ) β w
    let X := W ∘ hu.1.toHomeomorph.symm
    have hX (θ : Γ) : X (hu.1.toHomeomorph θ) = W θ := by
      simp only [X, Function.comp_apply, Homeomorph.symm_apply_apply]
    have hSmooth (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
        ContDiffAt ℝ 1 (fun y => X (B.param i y)) x := by
      obtain ⟨_, _, _, hgeom⟩ := hg
      let f (y : Vec l) := (β, y)
      have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
      have hgf := contDiffOn_labelPartial (hU.prod (A.param i).open_source) (hgeom.2.1 i)
      have hcont := (hgf.clm_apply (contDiffOn_const (c := w))).comp hf.contDiffOn
        (show MapsTo f (A.param i).source (U ×ˢ (A.param i).source) from fun _ hy => ⟨hβ, hy⟩)
      have hcontAt := (hcont.contDiffAt ((A.param i).open_source.mem_nhds hx)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)
      convert hcontAt using 1
      funext y
      change X (hu.1.toHomeomorph (A.param i y)) = W (A.param i y)
      exact hX _
    have hTangent (θ : range (linkDirection u.val)) : ⟪θ.val, X θ⟫_ℝ = 0 := by
      obtain ⟨z, rfl⟩ := hu.1.toHomeomorph.surjective θ
      change ⟪linkDirection u.val z, X (hu.1.toHomeomorph z)⟫_ℝ = 0
      rw [hX, ← hv]
      exact inner_radius_fderiv_of_unit (f := fun b => linkDirection (v b) z)
        (fun b => mem_sphere_zero_iff_norm.mp (linkDirection_mem_sphere (v b) z (hs z))) β w
    calc
      _ = ∑ j, ∫ x in simonPrecompactAngularCell D j,
          p.1 ^ (k - 1) * (Real.sqrt (linkChartMetric (B.param (D.index j)) x).det *
            modelLinkFrameAccelerationTrace B X (D.index j) x) := by
        apply Finset.sum_congr rfl
        intro j _
        apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D j)
        intro x hx
        exact hg.degreeOneValueChartCoefficient_constantCylinder hU hk a β hβ u hu hv w X hX
          p (D.index j) (closedBall_subset_simonAngularSource D j
            (simonPrecompactAngularCell_subset_closedBall D j hx))
      _ = 0 := by
        have htrace : (∑ j, ∫ x in simonPrecompactAngularCell D j,
            Real.sqrt (linkChartMetric (B.param (D.index j)) x).det *
              modelLinkFrameAccelerationTrace B X (D.index j) x) = 0 :=
          sum_degreeOneAngularTrace_constantMinimalLink D u hu X hSmooth hTangent
        simp only [integral_const_mul, ← Finset.mul_sum, htrace, mul_zero]
  | succ j =>
    simp only [simonPhysicalAmplitudeCoefficient,
      simonPhysicalAmplitudeChartCoefficient_degreeOneFlux_constantCylinder A hs v hk a β w j p,
      integral_zero, Finset.sum_const_zero]

/-- Every translated cylinder with a constant normalized minimal-link label
and zero complementary height has zero signed degree-one source. -/
theorem HasSimonGaugeModelGeometry.degreeOneSource_constantCylinder
    [CompactSpace Γ] (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hk : k = l + 1)
    (a : Vec d) (β : chart.domain) (hβ : β.val ∈ U) (hv : v β.val = (chart.height β).val) :
    simonDegreeOneSource A hs D v hk (fun _ => a) (fun _ => β.val)
      (0 : Point n → C(Γ, Vec d)) = 0 := by
  funext p
  have hcoef (w : linkDegreeOneSubspace A k) (c : Fin ((n + 1) + 1)) :
      simonPhysicalAmplitudeCoefficient A D v hk (fun _ => a) (fun _ => β.val) 0 0 w 0 c =
        fun _ => 0 :=
    funext (hg.degreeOneCoefficient_constantCylinder hU D hk a β.val hβ
      (chart.height β) (chart.minimal β) hv w c)
  have hbal (w : linkDegreeOneSubspace A k) :
      simonPhysicalTestedBalance A D v hk (fun _ => a) (fun _ => β.val) 0 0 w 0 p = 0 := by
    simp [simonPhysicalTestedBalance, hcoef, dirDeriv]
  have hder (e : Point n) : dirDeriv e (fun _ : Point n => β.val) = fun _ => 0 := by
    funext q
    simp [dirDeriv]
  have hop : degreeOneOp k (fun _ : Point n => β.val) p = 0 := by
    simp only [degreeOneOp, hder]
    simp [dirDeriv]
  simp [simonDegreeOneSource, simonDegreeOneEuler, hop, hbal, simonJacobiCurrentVector]

end
end Schauder.Analyticity
