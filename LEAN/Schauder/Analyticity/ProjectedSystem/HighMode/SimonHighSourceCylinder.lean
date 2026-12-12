import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneSourceCylinder
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCylinderChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelFrameFirstVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence

/-! # Constant minimal cylinders produce zero high-mode forcing -/

namespace Schauder.Analyticity

open Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 1500
set_option cleanup.letToHave false

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

/-- On a translated constant cylinder the height gradient enters a base
column exactly as its transported transverse displacement. -/
theorem HasSimonGaugeModelGeometry.highFluxChartCoefficient_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hv : v β = u.val)
    (η : C(Γ, Vec d)) (j : Fin (n + 1)) (p : Point n) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source) :
    let B := deformedLinkAtlas A u hu
    simonPhysicalAmplitudeChartCoefficient A v hk (fun _ => a) (fun _ => β) 0 0 0 η
      j.succ i p x =
      p.1 ^ (k - 1) * (simonBaseCoordinate n j (radialDir n) *
        (Real.sqrt (linkChartMetric (B.param i) x).det *
          ⟪(B.param i x).val, linkPolarNormalTransportAt (v β) (A.param i x) (η (A.param i x))⟫_ℝ)) := by
  intro B
  let θ := A.param i x
  let T := linkPolarNormalTransportAt (v β) θ
  let L := simonBaseCoordinate n j
  let w := η θ
  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β, 0, 0, 0, 0, 0)
  let Y : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (0, 0, 0, 0, L.smulRight w, 0)
  let Z : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (0, L.smulRight (T w), 0, 0, 0, 0)
  let F := simonAreaFirstJetDensity (n := n) A v hk i x
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let ν := Real.sqrt (linkChartMetric (B.param i) x).det
  have hμ : 0 < μ := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have hxB : x ∈ (B.param i).source := (deformedLinkAtlas_source A u hu i).symm ▸ hx
  have hν : 0 < ν := Real.sqrt_pos.mpr (B.posDef_chartMetric hxB).det_pos
  have hpos : 0 < F J := by
    change 0 < simonSliceEuclideanJetDensity A v hk i x β
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / μ
    rw [simonSliceEuclideanJetDensity_constantLabel hs, hv]
    exact div_pos hν hμ
  have hF := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hβ hpos).differentiableAt
    (by simp)
  have he (t : ℝ) : F (J + t • Y) = F (J + t • Z) := by
    have hb : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
      apply ContinuousLinearMap.ext
      intro q
      exact smul_zero t
    have hx' : t • (0 : Vec l →L[ℝ] Vec d) = 0 := by
      apply ContinuousLinearMap.ext
      intro q
      exact smul_zero t
    have hframes : simonSliceEuclideanJetFrame A v hk i x β
        (0 : Point n →L[ℝ] Vec d) 0 0 (t • L.smulRight w) 0 =
        simonSliceEuclideanJetFrame A v hk i x β (t • L.smulRight (T w)) 0 0 0 0 := by
      funext q
      simp only [simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
        ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply, map_zero, zero_add,
        θ, map_smul, T, w, add_comm]
    simp only [F, J, Y, Z, Prod.smul_mk, Prod.mk_add_mk, smul_zero, hb, hx', zero_add,
      add_zero, simonAreaFirstJetDensity, simonSliceEuclideanJetDensity, hframes]
  have hcov : fderiv ℝ F J Y = fderiv ℝ F J Z := by
    calc
      _ = deriv (fun t : ℝ => F (J + t • Y)) 0 := (hasDerivAt_areaJet_ray hF Y).deriv.symm
      _ = deriv (fun t : ℝ => F (J + t • Z)) 0 := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext he)
      _ = _ := (hasDerivAt_areaJet_ray hF Z).deriv
  have hcenter := hg.centerPartial_constantCylinder hU hk β hβ u hu hv i hx (L.smulRight (T w))
  change μ * fderiv ℝ F J Z = ν * ⟪linkDirection (v β) θ, (L.smulRight (T w)) (radialDir n)⟫_ℝ
    at hcenter
  have hθ : linkDirection (v β) θ = (B.param i x).val := by rw [hv]; rfl
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_right, hθ] at hcenter
  have hJ : simonPhysicalFieldJet A (fun _ : Point n => a) (fun _ => β) 0 p i x = J := by
    simp [J, simonPhysicalFieldJet]
    apply ContinuousLinearMap.ext
    intro q
    exact smul_zero p.1⁻¹
  simp only [simonPhysicalAmplitudeChartCoefficient, hJ, Fin.cases_succ,
    simonAmplitudeGradientJet, ContinuousLinearMap.smulRight_zero, smul_zero]
  change (p.1 ^ (k - 1) * μ) * fderiv ℝ F J Y =
    p.1 ^ (k - 1) * (L (radialDir n) * (ν * ⟪(B.param i x).val, T w⟫_ℝ))
  rw [hcov, mul_assoc, hcenter, mul_left_comm ν]

/-- The pure height value coefficient at a constant cylinder is the angular
first variation on the deformed link, with the physical radial weight. -/
theorem HasSimonGaugeModelGeometry.highValueChartCoefficient_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hv : v β = u.val)
    (η : C(Γ, Vec d)) (W : range (linkDirection u.val) → Vec d)
    (hW : ∀ θ : Γ, W (hu.1.toHomeomorph θ) = linkPolarNormalTransportAt (v β) θ (η θ))
    (p : Point n) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hη : DifferentiableAt ℝ (fun y => η (A.param i y)) x) :
    let B := deformedLinkAtlas A u hu
    simonPhysicalAmplitudeChartCoefficient A v hk (fun _ => a) (fun _ => β) 0 0 0 η 0 i p x =
      p.1 ^ (k - 1) * (p.1⁻¹ * (Real.sqrt (linkChartMetric (B.param i) x).det *
        modelLinkFrameAccelerationTrace B W i x)) := by
  intro B
  let e := B.param i
  have hxe : x ∈ e.source := (deformedLinkAtlas_source A u hu i).symm ▸ hx
  have hsB (θ : range (linkDirection u.val)) : ‖θ.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hu.2.2.choose_spec.1.2.1 θ.property)
  let N (y : Vec l) := linkPolarNormalTransportAt (v β) (A.param i y)
  let E (y : Vec l) := η (A.param i y)
  have hP : DifferentiableAt ℝ N x := by
    obtain ⟨_, _, _, _, _, hN, _⟩ := hg
    let P (z : linkDegreeOneSubspace A k × Vec l) := linkPolarNormalTransportAt (v z.1) (A.param i z.2)
    have hNP : ContDiffAt ℝ ∞ P (β, x) := (hN i).contDiffAt
      ((hU.prod (A.param i).open_source).mem_nhds ⟨hβ, hx⟩)
    have hpair : DifferentiableAt ℝ (fun y : Vec l => (β, y)) x :=
      (differentiableAt_const β).prodMk differentiableAt_id
    have hp : DifferentiableAt ℝ P (β, x) := hNP.differentiableAt (by simp)
    change DifferentiableAt ℝ (P ∘ fun y : Vec l => (β, y)) x
    exact hp.comp x hpair
  have hWP : (fun y => W (e y)) = fun y => N y (E y) := funext fun y => hW (A.param i y)
  have hDW (ξ : Vec l) : fderiv ℝ (fun y => W (e y)) x ξ =
      (fderiv ℝ N x ξ) (E x) + N x (fderiv ℝ E x ξ) := by
    rw [hWP]
    have h := (hP.hasFDerivAt.clm_apply hη.hasFDerivAt).fderiv
    rw [h]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have hθ : (fun y => linkDirection (v β) (A.param i y)) = fun y => (e y).val := by
    funext y
    rw [hv]
    rfl
  let q := p.1⁻¹ • E x
  let θ := (e x).val
  let D := fderiv ℝ (fun y => (e y).val) x
  let Z := p.1⁻¹ • fderiv ℝ (fun y => W (e y)) x
  let G := p.1⁻¹ • fderiv ℝ E x
  let Y := fderiv ℝ N x
  let T := simonEuclideanChartCoords n hk
  let S := (splitCoords d n).symm
  let radial := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let axial := ContinuousLinearMap.snd ℝ ℝ (Vec n)
  let base := ContinuousLinearMap.fst ℝ (Point n) (Vec l)
  let angular := ContinuousLinearMap.snd ℝ (Point n) (Vec l)
  let CL (t : ℝ) : Vec (k+n) →L[ℝ] Vec (d+n) := S.toContinuousLinearMap.comp
    ((((radial.smulRight θ).comp base + (D + t • Z).comp angular).prod (axial.comp base)).comp
      T.toContinuousLinearMap)
  have hCL (t : ℝ) (z : Vec (k+n)) :
      CL t z = S ((T z).1.1 • θ + (D (T z).2 + t • Z (T z).2), (T z).1.2) := rfl
  have hZ (ξ : Vec l) (t : ℝ) : (Y ξ) (t • q) + N x ((t • G) ξ) = t • Z ξ := by
    change ((fderiv ℝ N x) ξ) (t • (p.1⁻¹ • E x)) +
      N x (t • (p.1⁻¹ • fderiv ℝ E x ξ)) =
        t • (p.1⁻¹ • fderiv ℝ (fun y => W (e y)) x ξ)
    rw [hDW]
    simp only [map_smul, smul_add]
  let raw (t : ℝ) := simonSliceEuclideanJetDensity A v hk i x β
    (0 : Point n →L[ℝ] Vec d) 0 (t • q) 0 (t • G)
  have hcol (t : ℝ) :
      simonSliceEuclideanJetFrame A v hk i x β (0 : Point n →L[ℝ] Vec d) 0 (t • q) 0 (t • G) =
        fun j => CL t (EuclideanSpace.single j 1) := by
    funext j
    rw [hCL]
    let z := T (EuclideanSpace.single j 1)
    change S (simonSliceBaseTangent v (A.param i x) β 0 0 (t • q) 0 z.1 +
      simonSliceAngularTangent A v i x β (t • q) ((t • G) z.2) z.2) =
      S (z.1.1 • θ + (D z.2 + t • Z z.2), z.1.2)
    have hz : (0 : Vec d →L[ℝ] Vec d) (t • q) = 0 := rfl
    simp only [simonSliceBaseTangent, simonSliceAngularTangent, Prod.mk_add_mk,
      zero_add, map_zero, add_zero, hz, hθ, congrFun hθ x]
    change S (z.1.1 • θ + (D z.2 + (Y z.2) (t • q) + N x ((t • G) z.2)), z.1.2) = _
    rw [add_assoc (D z.2), hZ]
  let F := simonModelBaseAngularFrame (n := n) B i x
  let L := simonHorizontalAccelerationFrame B (fun _ : Point n => W) p i x
  have hcols (t : ℝ) :
      (Sum.elim (fun j => CL t (T.symm (coordDir n j, 0)))
        (fun a : Fin l => CL t (T.symm (0, EuclideanSpace.single a 1)))) =
        fun j => F j + t • L j := by
    funext j
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, hCL, ContinuousLinearEquiv.apply_symm_apply, map_zero, smul_zero,
        add_zero, F, L, simonHorizontalAccelerationFrame, simonModelBaseAngularFrame,
        simonModelSplitFrame, dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply,
        ← Prod.zero_eq_mk]
      rfl
    | inr j =>
      simp only [Sum.elim_inr, hCL, ContinuousLinearEquiv.apply_symm_apply,
        F, L, simonHorizontalAccelerationFrame, simonModelBaseAngularFrame, simonModelSplitFrame]
      change S ((0 : ℝ) • θ + (D (EuclideanSpace.single j 1) + t • Z (EuclideanSpace.single j 1)),
        (0 : Vec n)) =
        S (D (EuclideanSpace.single j 1), 0) + t • S (Z (EuclideanSpace.single j 1), 0)
      rw [← map_smul S, ← map_add S]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_smul, zero_add]
  have hframe (t : ℝ) : raw t = Real.sqrt (gram ℝ (fun j => F j + t • L j)).det := by
    change Real.sqrt (gram ℝ (simonSliceEuclideanJetFrame A v hk i x β
      (0 : Point n →L[ℝ] Vec d) 0 (t • q) 0 (t • G))).det = _
    rw [hcol]
    have he := regularChartJacobian_sq_eq_simonBaseAngularGram hk (CL t)
    change regularChartJacobian (CL t) ^ 2 = (gram ℝ (Sum.elim
      (fun j => CL t (T.symm (coordDir n j, 0)))
      (fun a : Fin l => CL t (T.symm (0, EuclideanSpace.single a 1))))).det at he
    rw [hcols] at he
    change regularChartJacobian (CL t) = _
    rw [← he]
    exact (Real.sqrt_sq (show 0 ≤ regularChartJacobian (CL t) from Real.sqrt_nonneg _)).symm
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let ν := Real.sqrt (linkChartMetric e x).det
  have hμ : 0 < μ := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have hν : 0 < ν := Real.sqrt_pos.mpr (B.posDef_chartMetric hxe).det_pos
  have hr₀ : raw 0 = ν := by
    unfold raw
    have hz : (0 : ℝ) • G = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      change (0 : ℝ) • G y = 0
      exact zero_smul ℝ _
    rw [zero_smul ℝ q, hz, simonSliceEuclideanJetDensity_constantLabel hs, hv]
    rfl
  have hm : Real.sqrt (gram ℝ F).det = ν := by
    simpa only [zero_smul, add_zero] using (hframe 0).symm.trans hr₀
  have hp : 0 < (gram ℝ F).det := Real.sqrt_pos.mp (hm.trans_gt hν)
  have hvar : modelFrameFirstVariation F L =
      p.1⁻¹ * modelLinkFrameAccelerationTrace B W i x := by
    simpa only [dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply, inner_zero_right, zero_add]
      using modelFrameFirstVariation_horizontalAcceleration B hsB (fun _ : Point n => W) p i hxe
  have hrel := hasDerivAt_relativeGramArea_modelFrameFirstVariation F L hp
  rw [hvar, hm] at hrel
  have hrawD : HasDerivAt (fun t => raw t / μ)
      (p.1⁻¹ * modelLinkFrameAccelerationTrace B W i x * ν / μ) 0 := by
    convert (hrel.mul_const ν).div_const μ using 1
    funext t
    rw [hframe, div_mul_cancel₀ _ hν.ne']

  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β, 0, 0, 0, 0, 0)
  let I : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (0, 0, 0, q, 0, G)
  let f := simonAreaFirstJetDensity (n := n) A v hk i x
  have hpos : 0 < f J := by
    change 0 < simonSliceEuclideanJetDensity A v hk i x β
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / μ
    rw [simonSliceEuclideanJetDensity_constantLabel hs, hv]
    exact div_pos hν hμ
  have hd := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hβ hpos).differentiableAt
    (by simp)
  have he : (fun t : ℝ => f (J + t • I)) = fun t => raw t / μ := by
    funext t
    have hb : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      exact smul_zero t
    have hslots : J + t • I = (β, 0, 0, t • q, 0, t • G) := by
      simp only [J, I, Prod.smul_mk, Prod.mk_add_mk, smul_zero, hb, add_zero, zero_add]
    rw [hslots]
    rfl
  have hray := hasDerivAt_areaJet_ray hd I
  change HasDerivAt (fun t : ℝ => f (J+t • I)) (fderiv ℝ f J I) 0 at hray
  rw [he] at hray
  have hJet : simonPhysicalFieldJet A (fun _ : Point n => a) (fun _ => β) 0 p i x = J := by
    simp [J, simonPhysicalFieldJet]
    apply ContinuousLinearMap.ext
    intro z
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero _
  have hI : simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x = I := rfl
  simp only [simonPhysicalAmplitudeChartCoefficient, hJet, Fin.cases_zero, hI]
  change (p.1 ^ (k - 1) * μ) * fderiv ℝ f J I = _
  rw [hray.unique hrawD]
  change (p.1 ^ (k - 1) * μ) * (p.1⁻¹ * modelLinkFrameAccelerationTrace B W i x * ν / μ) =
    p.1 ^ (k - 1) * (p.1⁻¹ * (ν * modelLinkFrameAccelerationTrace B W i x))
  field_simp [hμ.ne']

/-- The area balance tested in a fixed height direction vanishes at positive
radius on every translated cylinder with constant minimal link label. -/
theorem HasSimonGaugeModelGeometry.highTestedBalance_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hv : v β = u.val)
    (η : SmoothNormalSection A) (p : Point n) (hp : 0 < p.1) :
    simonPhysicalTestedBalance A D v hk (fun _ => a) (fun _ => β) 0 0 0
      (simonJacobiFixedField A η) p = 0 := by
  let B := deformedLinkAtlas A u hu
  let w := simonJacobiFixedField A η
  let e := hu.1.toHomeomorph
  let W (θ : Γ) := linkPolarNormalTransportAt (v β) θ (w θ)
  let X := W ∘ e.symm
  have hX (θ : Γ) : X (e θ) = W θ := by
    simp only [X, Function.comp_apply, Homeomorph.symm_apply_apply]
  have hη (i : Fin A.count) : ContDiffOn ℝ ∞ (fun x => w (A.param i x)) (A.param i).source :=
    contDiffOn_infty.mpr (η.property i)
  have hSmooth (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ 1 (fun y => X (B.param i y)) x := by
    obtain ⟨_, _, _, hgeom⟩ := hg
    let f (y : Vec l) := (β, y)
    have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
    have hcomp := (hgeom.2.2.1 i).comp hf.contDiffOn
      (show MapsTo f (A.param i).source (U ×ˢ (A.param i).source) from fun _ hy => ⟨hβ, hy⟩)
    have hcont := (hcomp.clm_apply (hη i)).contDiffAt ((A.param i).open_source.mem_nhds hx)
    have hcont' : ContDiffAt ℝ 1 (fun y => W (A.param i y)) x := hcont.of_le (by simp)
    convert hcont' using 1
    funext y
    exact hX (A.param i y)
  let C := simonPhysicalAmplitudeCoefficient (n := n) A D v hk (fun _ => a) (fun _ => β) 0 0 0 w
  let M := ∫ θ, ⟪θ.val, X θ⟫_ℝ ∂B.riemannianVolume
  let L (j : Fin (n + 1)) := simonBaseCoordinate n j (radialDir n)
  have hflux (j : Fin (n + 1)) : C j.succ = fun q => q.1 ^ (k - 1) * (L j * M) := by
    funext q
    calc
      _ = ∑ h, ∫ x in simonPrecompactAngularCell D h, q.1 ^ (k - 1) * (L j *
          (Real.sqrt (linkChartMetric (B.param (D.index h)) x).det *
            ⟪(B.param (D.index h) x).val, X (B.param (D.index h) x)⟫_ℝ)) := by
        apply Finset.sum_congr rfl
        intro h _
        apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D h)
        intro x hx
        have hx' := closedBall_subset_simonAngularSource D h
          (simonPrecompactAngularCell_subset_closedBall D h hx)
        have hrow := hg.highFluxChartCoefficient_constantCylinder hU hk a β hβ u hu hv w j q
          (D.index h) hx'
        dsimp only at hrow
        let weight (z : Vec d) := q.1 ^ (k - 1) * (L j *
          (Real.sqrt (linkChartMetric (B.param (D.index h)) x).det *
            ⟪(B.param (D.index h) x).val, z⟫_ℝ))
        exact hrow.trans (congrArg weight (hX (A.param (D.index h) x)).symm)
      _ = _ := by
        have hm : (∑ h, ∫ x in simonPrecompactAngularCell D h,
            Real.sqrt (linkChartMetric (B.param (D.index h)) x).det *
              ⟪(B.param (D.index h) x).val, X (B.param (D.index h) x)⟫_ℝ) = M :=
          sum_innerRadial_constantMinimalLink D u hu X hSmooth
        simp only [integral_const_mul, ← Finset.mul_sum, hm]
  have hvalue : C 0 p = p.1 ^ (k - 1) * (p.1⁻¹ * ((l : ℝ) * M)) := by
    calc
      _ = ∑ h, ∫ x in simonPrecompactAngularCell D h, p.1 ^ (k - 1) * (p.1⁻¹ *
          (Real.sqrt (linkChartMetric (B.param (D.index h)) x).det *
            modelLinkFrameAccelerationTrace B X (D.index h) x)) := by
        apply Finset.sum_congr rfl
        intro h _
        apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D h)
        intro x hx
        have hx' := closedBall_subset_simonAngularSource D h
          (simonPrecompactAngularCell_subset_closedBall D h hx)
        exact hg.highValueChartCoefficient_constantCylinder hU hk a β hβ u hu hv w X hX p
          (D.index h) hx' (((hη (D.index h)).contDiffAt
            ((A.param (D.index h)).open_source.mem_nhds hx')).differentiableAt (by simp))
      _ = _ := by
        have hm : (∑ h, ∫ x in simonPrecompactAngularCell D h,
            Real.sqrt (linkChartMetric (B.param (D.index h)) x).det *
              modelLinkFrameAccelerationTrace B X (D.index h) x) = (l : ℝ) * M :=
          sum_angularTrace_constantMinimalLink D u hu X hSmooth
        simp only [integral_const_mul, ← Finset.mul_sum, hm]
  change (∑ j, dirDeriv (coordDir n j) (C j.succ) p) - C 0 p = 0
  rw [hvalue, sub_eq_zero]
  simp_rw [hflux]
  apply mul_left_cancel₀ hp.ne'
  rw [radial_mul_divergence_pow (k - 1) (fun j _ => L j * M) p
    (fun j => differentiableAt_const (L j * M)), show k - 1 = l by omega]
  have hL : L 0 = 1 := by simp [L, simonBaseCoordinate, radialDir]
  have hzero (j : Fin (n + 1)) : dirDeriv (coordDir n j) (fun _ : Point n => L j * M) p = 0 := by
    simp [dirDeriv]
  simp only [hL, one_mul, hzero, Finset.sum_const_zero, mul_zero, add_zero]
  rw [← mul_assoc p.1 (p.1 ^ l), mul_comm p.1 (p.1 ^ l), mul_assoc (p.1 ^ l),
    ← mul_assoc p.1, mul_inv_cancel₀ hp.ne', one_mul]

/-- For constant translated minimal cylinders the normalized physical Euler
balance vanishes against every smooth normal height test. -/
theorem HasSimonGaugeModelGeometry.highEulerTested_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (D : AnnularChartCover A)
    (chart : NormalizedLinkChart A k) (hk : k = l + 1) (a : Vec d)
    (β : chart.domain) (hβ : β.val ∈ U) (hv : v β.val = (chart.height β).val)
    (p : Point n) (hp : 0 < p.1) (η : SmoothNormalSection A) :
    simonHighEulerTested A D v hk (fun _ => a) (fun _ => β.val)
      (fun _ => SimonCompactJacobiTest.zeroSection A) p η = 0 := by
  have hzero : (simonJacobiFixedField A ∘ fun _ : Point n =>
      SimonCompactJacobiTest.zeroSection A) = 0 := by
    funext q
    exact simonJacobiFixedField_zeroSection A
  rw [simonHighEulerTested, hzero,
    hg.highTestedBalance_constantCylinder hU D hk a β.val hβ (chart.height β)
      (chart.minimal β) hv η p hp, zero_div]

/-- Every translated constant minimal cylinder admits a geometric high
Euler representative and that representative is zero. -/
theorem HasSimonGaugeModelGeometry.highEulerRepresentative_constantCylinder
    [CompactSpace Γ] (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hk : k = l + 1)
    (a : Vec d) (β : chart.domain) (hβ : β.val ∈ U) (hv : v β.val = (chart.height β).val)
    (p : Point n) (hp : 0 < p.1) :
    IsSimonHighEulerRepresentative A hs D v hk (fun _ => a) (fun _ => β.val)
      (fun _ => SimonCompactJacobiTest.zeroSection A) p 0 := by
  refine ⟨Submodule.zero_mem _, fun η _ => ?_⟩
  rw [hg.highEulerTested_constantCylinder hU D chart hk a β hβ hv p hp η]
  exact inner_zero_left _

/-- The signed high source vanishes on every translated constant minimal
cylinder at positive radius, for any precompact angular cover. -/
theorem HasSimonGaugeModelGeometry.highSource_constantCylinder
    [CompactSpace Γ] (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hk : k = l + 1)
    (a : Vec d) (β : chart.domain) (hβ : β.val ∈ U) (hv : v β.val = (chart.height β).val)
    (p : Point n) (hp : 0 < p.1) :
    simonHighSource A hs D v hk (fun _ => a) (fun _ => β.val)
      (fun _ => SimonCompactJacobiTest.zeroSection A) p
      ⟨0, hg.highEulerRepresentative_constantCylinder hU D chart hk a β hβ hv p hp⟩ = 0 := by
  rw [simonHighSource_eq_sub A hs D v hk _ _ _ _ _
    (hg.highEulerRepresentative_constantCylinder hU D chart hk a β hβ hv p hp),
    simonScaledHighJacobi_zeroSection A hs, sub_zero]

end
end Schauder.Analyticity
