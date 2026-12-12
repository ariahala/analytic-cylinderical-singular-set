import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleChartAreaVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTrialDensity

/-! # The degree-one source as the independent label derivative of the area -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}



set_option maxHeartbeats 1150000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The intrinsic density evaluated along the independent link-value jet.
All first derivative slots and the divided height are held fixed. -/
noncomputable def degreeOneValueJetDensityPath (hk : k = l+1) (i : Fin A.count)
    (p : Point n) (x : Vec l) (u : ↥(linkDegreeOneSubspace A k)) (s : ℝ) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x ((P.gauge p).2 + s • u)
    (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
    (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun y => P.height y (A.param i x)) p)
    (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) /
    Real.sqrt (linkChartMetric (A.param i) x).det

/-- At every nearby constant label perturbation, the metric Jacobian equals
the same fixed jet expression evaluated at the displaced label. -/
theorem jacobian_constantLabelVariation_eq (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} {x : Vec l} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) (hx : x ∈ (A.param i).source)
    (u : ↥(linkDegreeOneSubspace A k)) (s : ℝ) (hs : (P.gauge p).2 + s • u ∈ U) :
    regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk i (fun _ => 0) (fun _ => (0,u)) s)
      ((simonEuclideanChartCoords n hk).symm (p,x))) = p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det *
      P.degreeOneValueJetDensityPath hk i p x u s := by
  let T := simonEuclideanChartCoords n hk
  let G := fun y => P.gauge y + s • (0,u)
  have htrial : P.tripleVariationChart hk i (fun _ => 0) (fun _ => (0,u)) s = simonTrialChart A v P.height G hk i := by
    funext z
    simp [tripleVariationChart, tripleVariationPath, simonTrialChart, simonSlicePoint, ContinuousMap.smul_apply, G]
  have hGval (y : Point n) : G y = ((P.gauge y).1, (P.gauge y).2+s • u) := by
    change ((P.gauge y).1 + s • (0 : Vec d), (P.gauge y).2 + s • u) = _
    simp
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hpO := simonBase_subset_iUnion_physicalAnnularBaseBall τ hp
  have hbase := (P.gauge_smooth.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)
  obtain ⟨_,_,_,hg⟩ := hgeom
  have hjoint : ((G p).2,x) ∈ U ×ˢ (A.param i).source := ⟨by simpa [hGval] using hs,hx⟩
  have hopen := hU.prod (A.param i).open_source
  have hpx : (p,x) ∈ O ×ˢ (A.param i).source := ⟨hpO,hx⟩
  have hV := ((P.height_chart_smooth i).contDiffAt ((hO.prod (A.param i).open_source).mem_nhds hpx)).differentiableAt (by simp)
  have hθ := ((hg.2.1 i).contDiffAt (hopen.mem_nhds hjoint)).differentiableAt (by simp)
  have hL := ((hg.2.2.1 i).contDiffAt (hopen.mem_nhds hjoint)).differentiableAt (by simp)
  have hJ := regularChartJacobian_simonTrialChart v P.height G hk i (T.symm (p,x)) p x (T.apply_symm_apply _)
    hp.1.1 (hbase.add_const _) hV hθ hL
  have hβ : fderiv ℝ (fun y => (G y).2) p = fderiv ℝ (fun y => (P.gauge y).2) p := by
    simp only [hGval]
    exact (hbase.snd.hasFDerivAt.add_const _).fderiv
  have hcenter : (fun y => (G y).1) = (fun y => (P.gauge y).1) := by
    funext y
    rw [hGval]
  have hVx : DifferentiableAt ℝ (fun y => P.height p (A.param i y)) x :=
    hV.comp x (f := fun y => (p,y)) ((differentiableAt_const p).prodMk differentiableAt_id)
  have hQ : fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x =
      p.1⁻¹ • fderiv ℝ (fun y => P.height p (A.param i y)) x := (hVx.hasFDerivAt.const_smul _).fderiv
  rw [htrial,hJ,hcenter,hβ,hGval]
  unfold degreeOneValueJetDensityPath
  rw [hQ]
  have hc (a m t : ℝ) (hm : m ≠ 0) : a*t = a*m*(t/m) := by field_simp
  exact hc _ _ _ (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'


end SimonPhysicalSlice
end Schauder.Analyticity
