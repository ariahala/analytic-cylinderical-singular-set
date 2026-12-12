import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceTangentVectors
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceJointSmooth

/-! # The scaled tangent formulas for the realized physical slice -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

private theorem differentiableAt_fixed_right {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X × Y → Z} {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x,y)) :
    DifferentiableAt ℝ (fun t => F (t,y)) x :=
  hF.comp x (differentiableAt_id.prodMk (differentiableAt_const y))

private theorem differentiableAt_fixed_left {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X × Y → Z} {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x,y)) :
    DifferentiableAt ℝ (fun t => F (x,t)) y :=
  hF.comp y ((differentiableAt_const x).prodMk differentiableAt_id)

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option synthInstance.maxHeartbeats 100000 in
/-- The base derivative formula on a solved physical slice. It gives the
radial and axial columns in the same gauge and height as the realization. -/
theorem SimonPhysicalSlice.fderiv_simonSlicePoint_base_apply
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (i : Fin A.count) {p : Point n} {x : Vec l}
    (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U) (u : Point n) :
    fderiv ℝ (fun z => simonSlicePoint v P.height P.gauge z (A.param i x)) p u =
      simonSliceBaseTangent v (A.param i x) (P.gauge p).2
        (fderiv ℝ (fun z => (P.gauge z).1) p u) (p.1 • fderiv ℝ (fun z => (P.gauge z).2) p u)
        (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun z => P.height z (A.param i x)) p u) u := by
  obtain ⟨D, parent, _, hgeom⟩ := hmodel
  obtain ⟨c, hc⟩ := mem_iUnion.mp hp
  have hr := (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hc).ne'
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hpx : (p,x) ∈ (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ
      (A.param i).source := ⟨hp,hx⟩
  have hbx : ((P.gauge p).2,x) ∈ U ×ˢ (A.param i).source := ⟨hb,hx⟩
  have hG := (P.gauge_smooth.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hV := ((P.height_chart_smooth i).contDiffAt
    ((hO.prod (A.param i).open_source).mem_nhds hpx)).differentiableAt (by simp)
  have hmodel_open := hU.prod (A.param i).open_source
  have hdir := differentiableAt_fixed_right
    (((hgeom.2.1 i).contDiffAt (hmodel_open.mem_nhds hbx)).differentiableAt (by simp))
  have htransport := differentiableAt_fixed_right
    (((hgeom.2.2.1 i).contDiffAt (hmodel_open.mem_nhds hbx)).differentiableAt (by simp))
  simpa only [SimonPhysicalSlice.dividedHeight, ContinuousMap.smul_apply] using
    Schauder.Analyticity.fderiv_simonSlicePoint_base_apply v P.height P.gauge hr
      (A.param i x) hG (differentiableAt_fixed_right hV) hdir htransport u

set_option synthInstance.maxHeartbeats 100000 in
/-- The angular column on a solved physical slice, expressed using its
actual divided height and its angular derivative. -/
theorem SimonPhysicalSlice.inv_smul_fderiv_simonSlicePoint_angular_apply
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (i : Fin A.count) {p : Point n} {x : Vec l}
    (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U) (ξ : Vec l) :
    p.1⁻¹ • fderiv ℝ (fun z => simonSlicePoint v P.height P.gauge p (A.param i z)) x ξ =
      simonSliceAngularTangent A v i x (P.gauge p).2
        (P.dividedHeight p (A.param i x))
        (fderiv ℝ (fun z => P.dividedHeight p (A.param i z)) x ξ) ξ := by
  obtain ⟨D, parent, _, hgeom⟩ := hmodel
  obtain ⟨c,hc⟩ := mem_iUnion.mp hp
  have hr := (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hc).ne'
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hpx : (p,x) ∈ (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ
      (A.param i).source := ⟨hp,hx⟩
  have hbx : ((P.gauge p).2,x) ∈ U ×ˢ (A.param i).source := ⟨hb,hx⟩
  have hV := differentiableAt_fixed_left (((P.height_chart_smooth i).contDiffAt
    ((hO.prod (A.param i).open_source).mem_nhds hpx)).differentiableAt (by simp))
  have hmodel_open := hU.prod (A.param i).open_source
  have hdir := differentiableAt_fixed_left
    (((hgeom.2.1 i).contDiffAt (hmodel_open.mem_nhds hbx)).differentiableAt (by simp))
  have htransport := differentiableAt_fixed_left
    (((hgeom.2.2.1 i).contDiffAt (hmodel_open.mem_nhds hbx)).differentiableAt (by simp))
  have hQ :
      fderiv ℝ (fun z => P.dividedHeight p (A.param i z)) x =
        p.1⁻¹ • fderiv ℝ (fun z => P.height p (A.param i z)) x := by
    exact (hV.hasFDerivAt.const_smul p.1⁻¹).fderiv
  rw [hQ, smul_apply]
  simpa only [SimonPhysicalSlice.dividedHeight, ContinuousMap.smul_apply] using
    Schauder.Analyticity.inv_smul_fderiv_simonSlicePoint_angular_apply
      A v P.height P.gauge i hr hV hdir htransport ξ

private theorem fderiv_prod_apply_eq_add_fixed {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X × Y → Z} {p : X} {x : Y} (hF : DifferentiableAt ℝ F (p,x)) (u : X) (ξ : Y) :
    fderiv ℝ F (p,x) (u,ξ) =
      fderiv ℝ (fun t => F (t,x)) p u + fderiv ℝ (fun t => F (p,t)) x ξ := by
  have hleft : HasFDerivAt (fun t : X => (t,x))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] Y)) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const p (c := x))
  have hright : HasFDerivAt (fun t : Y => (p,t))
      ((0 : Y →L[ℝ] X).prod (ContinuousLinearMap.id ℝ Y)) x :=
    (hasFDerivAt_const x (c := p)).prodMk (hasFDerivAt_id x)
  have h₁ := hF.hasFDerivAt.comp p hleft
  have h₂ := hF.hasFDerivAt.comp x hright
  rw [show fderiv ℝ (fun t => F (t,x)) p = _ from h₁.fderiv,
    show fderiv ℝ (fun t => F (p,t)) x = _ from h₂.fderiv]
  change fderiv ℝ F (p,x) (u,ξ) =
    fderiv ℝ F (p,x) (u,0) + fderiv ℝ F (p,x) (0,ξ)
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

set_option synthInstance.maxHeartbeats 100000 in
/-- The full chart differential is the sum of the base tangent and the
angular tangent multiplied by radius. This identifies both scaled column
formulas with the joint differential of the same parametrization. -/
theorem SimonPhysicalSlice.fderiv_simonSlicePoint_chart_apply
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (i : Fin A.count) {p : Point n} {x : Vec l}
    (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U) (u : Point n) (ξ : Vec l) :
    fderiv ℝ (fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2))
        (p,x) (u,ξ) =
      simonSliceBaseTangent v (A.param i x) (P.gauge p).2
        (fderiv ℝ (fun z => (P.gauge z).1) p u) (p.1 • fderiv ℝ (fun z => (P.gauge z).2) p u)
        (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun z => P.height z (A.param i x)) p u) u +
      p.1 • simonSliceAngularTangent A v i x (P.gauge p).2
        (P.dividedHeight p (A.param i x))
        (fderiv ℝ (fun z => P.dividedHeight p (A.param i z)) x ξ) ξ := by
  have hF := (P.contDiffAt_simonSlicePoint_chart hU hmodel i hp hx hb).differentiableAt (by simp)
  obtain ⟨c,hc⟩ := mem_iUnion.mp hp
  have hr := (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hc).ne'
  rw [fderiv_prod_apply_eq_add_fixed hF u ξ, P.fderiv_simonSlicePoint_base_apply hU hmodel i hp hx hb,
    ← P.inv_smul_fderiv_simonSlicePoint_angular_apply hU hmodel i hp hx hb, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

end

end Schauder.Analyticity
