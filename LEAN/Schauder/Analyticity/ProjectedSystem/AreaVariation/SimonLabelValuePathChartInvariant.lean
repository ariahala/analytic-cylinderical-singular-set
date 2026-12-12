import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonAngularChartTransition
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneTrialJet

/-! # Finite independent label-value variations in overlapping angular charts -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

private theorem differentiableAt_constantLabelVariation (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (u : ↥(linkDegreeOneSubspace A k)) (s : ℝ) (hs : (P.gauge p.val).2 + s • u ∈ U)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :
    DifferentiableAt ℝ (P.tripleVariationChart hk i (fun _ => 0) (fun _ => (0,u)) s)
      ((simonEuclideanChartCoords n hk).symm (p.val,x)) := by
  let G (z : Point n) := P.gauge z + s • (0,u)
  let F (w : Point n × Vec l) := simonSlicePoint v P.height G w.1 (A.param i w.2)
  let T := simonEuclideanChartCoords n hk
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have hO : IsOpen O := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hp := simonBase_subset_iUnion_physicalAnnularBaseBall τ p.property
  have hG : DifferentiableAt ℝ G p.val := ((P.gauge_smooth.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).add_const _
  have hGj : DifferentiableAt ℝ (fun w : Point n × Vec l => G w.1) (p.val,x) :=
    hG.comp (p.val,x) (f := Prod.fst) differentiableAt_fst
  let a (w : Point n × Vec l) := ((G w.1).2,w.2)
  have ha : DifferentiableAt ℝ a (p.val,x) := hGj.snd.prodMk differentiableAt_snd
  have hj : a (p.val,x) ∈ U ×ˢ (A.param i).source := ⟨hs,hx⟩
  have hnear := (hU.prod (A.param i).open_source).mem_nhds hj
  obtain ⟨_,_,_,hg⟩ := hm
  have hθ := (((hg.2.1 i).contDiffAt hnear).differentiableAt (by simp)).comp (p.val,x) ha
  have htr := (((hg.2.2.1 i).contDiffAt hnear).differentiableAt (by simp)).comp (p.val,x) ha
  have hpx : (p.val,x) ∈ O ×ˢ (A.param i).source := ⟨hp,hx⟩
  have hv := ((P.height_chart_smooth i).contDiffAt ((hO.prod (A.param i).open_source).mem_nhds hpx)).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.1) (p.val,x) :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec n)).differentiableAt.comp (p.val,x) (f := Prod.fst) differentiableAt_fst
  have hy : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.2) (p.val,x) :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec n)).differentiableAt.comp (p.val,x) (f := Prod.fst) differentiableAt_fst
  have hF : DifferentiableAt ℝ F (p.val,x) := ((hGj.fst.add (hr.smul hθ)).add (htr.clm_apply hv)).prodMk hy
  have hF' : DifferentiableAt ℝ F (T (T.symm (p.val,x))) := by rw [T.apply_symm_apply]; exact hF
  have he : P.tripleVariationChart hk i (fun _ => 0) (fun _ => (0,u)) s = (splitCoords d n).symm ∘ F ∘ T := by
    funext z
    simp [tripleVariationChart,tripleVariationPath,simonSlicePoint,F,G,T,ContinuousMap.smul_apply]
  rw [he]
  exact (splitCoords d n).symm.differentiableAt.comp _ (hF'.comp _ T.differentiableAt)

/-- At every displaced label still in the analytic model domain, varying the
independent label value with all jets fixed gives the same relative area in
both angular charts. -/
theorem degreeOneValueJetDensityPath_eq_of_overlap (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (u : ↥(linkDegreeOneSubspace A k)) (s : ℝ) (hs : (P.gauge p.val).2 + s • u ∈ U)
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source)
    (he : A.param i x = A.param j y) :
    P.degreeOneValueJetDensityPath hk i p.val x u s = P.degreeOneValueJetDensityPath hk j p.val y u s := by
  let T := simonEuclideanChartCoords n hk
  let W := P.tripleVariationPath (fun _ => 0) (fun _ => (0,u)) s
  let L (b : Fin A.count) (z : Vec l) := fderiv ℝ (P.tripleVariationChart hk b (fun _ => 0) (fun _ => (0,u)) s) (T.symm (p.val,z))
  let H := fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x
  have hd : L i x = (L j y).comp (simonAngularFrameChange n hk H) :=
    fderiv_simonEuclideanVelocity_transition A hk W p.val hx hy he (P.differentiableAt_constantLabelVariation hk p hU hm u s hs hy)
  have hJ : regularChartJacobian (L i x) = regularChartJacobian (L j y) * ‖H.toLinearMap.det‖ := by
    rw [hd,regularChartJacobian_comp_source,det_simonAngularFrameChange]
  have hmi := chartDensity_eq_mul_transitionDet A hx hy he
  have HJ (a : Fin A.count) (z : Vec l) (hz : z ∈ (A.param a).source) :
      regularChartJacobian (L a z) = p.val.1^l * Real.sqrt (linkChartMetric (A.param a) z).det * P.degreeOneValueJetDensityPath hk a p.val z u s :=
    P.jacobian_constantLabelVariation_eq hk a hU hm p.property hz u s hs
  rw [HJ i x hx, HJ j y hy] at hJ
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l p.property.1.1.ne') (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne')
  calc
    _ = _ := hJ
    _ = _ := by rw [hmi]; ring

end SimonPhysicalSlice
end Schauder.Analyticity
