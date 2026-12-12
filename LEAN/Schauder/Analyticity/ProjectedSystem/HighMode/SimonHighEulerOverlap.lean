import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonAngularChartTransition
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiAmplitude

/-! # The unweighted pure-height variation on overlapping link charts -/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2200
set_option cleanup.letToHave false

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The relative Gram density of arbitrary smooth trial fields is intrinsic
on an angular chart overlap. No rank or stationarity assumption is needed. -/
theorem HasSimonGaugeModelGeometry.physicalFieldArea_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hr : 0 < p.1) (hbU : b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p, x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p, y)) :
    simonPhysicalFieldArea A v a b H p i x = simonPhysicalFieldArea A v a b H p j y := by
  let T := simonEuclideanChartCoords n hk
  let W (q : Point n) (θ : Γ) := (splitCoords d n).symm
    (simonSlicePoint v H (fun z => (a z, b z)) q θ)
  let L (c : Fin A.count) (z : Vec l) :=
    fderiv ℝ (simonTrialChart A v H (fun q => (a q, b q)) hk c) (T.symm (p, z))
  let C := fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x
  have hd : DifferentiableAt ℝ (simonEuclideanVelocity A hk j W) (T.symm (p, y)) := by
    obtain ⟨_, _, _, _, hdir, htr, _⟩ := hg
    have hu := (hU.prod (A.param j).open_source).mem_nhds
      (show (b p, y) ∈ U ×ˢ (A.param j).source from ⟨hbU, hy⟩)
    have hpar : DifferentiableAt ℝ (fun z : Point n × Vec l => (b z.1, z.2)) (p, y) :=
      (hb.comp _ differentiableAt_fst).prodMk differentiableAt_snd
    have hdir' := (((hdir j).contDiffAt hu).differentiableAt (by simp)).comp (p, y)
      (f := fun z : Point n × Vec l => (b z.1, z.2)) hpar
    have htr' := (((htr j).contDiffAt hu).differentiableAt (by simp)).comp (p, y)
      (f := fun z : Point n × Vec l => (b z.1, z.2)) hpar
    let F (z : Point n × Vec l) := simonSlicePoint v H (fun q => (a q, b q)) z.1 (A.param j z.2)
    have hbase : DifferentiableAt ℝ (fun z : Point n × Vec l => a z.1) (p, y) :=
      ha.comp (p, y) (f := Prod.fst) differentiableAt_fst
    have hrad : DifferentiableAt ℝ (fun z : Point n × Vec l => z.1.1) (p, y) :=
      (ContinuousLinearMap.fst ℝ ℝ (Vec n)).differentiableAt.comp (p, y)
        (f := Prod.fst) differentiableAt_fst
    have hax : DifferentiableAt ℝ (fun z : Point n × Vec l => z.1.2) (p, y) :=
      (ContinuousLinearMap.snd ℝ ℝ (Vec n)).differentiableAt.comp (p, y)
        (f := Prod.fst) differentiableAt_fst
    have hF : DifferentiableAt ℝ F (p, y) :=
      ((hbase.add (hrad.smul hdir')).add (htr'.clm_apply hHy)).prodMk hax
    let e := (splitCoords d n).symm
    change DifferentiableAt ℝ ((e ∘ F) ∘ T) (T.symm (p, y))
    have hF' : DifferentiableAt ℝ F (T (T.symm (p, y))) := (T.apply_symm_apply _) ▸ hF
    exact (e.differentiableAt.comp _ (f := F) hF').comp _ (f := T) T.differentiableAt
  have hL : L i x = (L j y).comp (simonAngularFrameChange n hk C) :=
    fderiv_simonEuclideanVelocity_transition A hk W p hx hy he hd
  have hJ : regularChartJacobian (L i x) = regularChartJacobian (L j y) * ‖C.toLinearMap.det‖ := by
    rw [hL, regularChartJacobian_comp_source, det_simonAngularFrameChange]
  have hJi : regularChartJacobian (L i x) =
      p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det * simonPhysicalFieldArea A v a b H p i x :=
    hg.regularChartJacobian_physicalFields hU a b H hk i (T.apply_symm_apply _) hr hx hbU ha hb hHx
  have hJj : regularChartJacobian (L j y) =
      p.1 ^ l * Real.sqrt (linkChartMetric (A.param j) y).det * simonPhysicalFieldArea A v a b H p j y :=
    hg.regularChartJacobian_physicalFields hU a b H hk j (T.apply_symm_apply _) hr hy hbU ha hb hHy
  rw [hJi, hJj] at hJ
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l hr.ne')
    (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne')
  calc
    _ = p.1 ^ l * Real.sqrt (linkChartMetric (A.param j) y).det *
        simonPhysicalFieldArea A v a b H p j y * ‖C.toLinearMap.det‖ := hJ
    _ = _ := by
      rw [chartDensity_eq_mul_transitionDet A hx hy he]
      change _ = (p.1 ^ l * (Real.sqrt (linkChartMetric (A.param j) y).det * ‖C.toLinearMap.det‖)) * _
      ring

private theorem physicalFieldJet_constantHeight (p : Point n) (i : Fin A.count) (x : Vec l)
    (η : C(Γ, Vec d)) :
    simonPhysicalFieldJet A (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k)
      (fun _ => η) p i x = simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x := by
  change ((0 : linkDegreeOneSubspace A k), fderiv ℝ (fun _ : Point n => (0 : Vec d)) p,
    p.1 • fderiv ℝ (fun _ : Point n => (0 : linkDegreeOneSubspace A k)) p, p.1⁻¹ • η (A.param i x),
    fderiv ℝ (fun _ : Point n => η (A.param i x)) p,
    p.1⁻¹ • fderiv ℝ (fun z : Vec l => η (A.param i z)) x) = _
  rw [simonAmplitudeValueJet]
  have hz : p.1 • (0 : Point n →L[ℝ] linkDegreeOneSubspace A k) = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    exact smul_zero p.1
  simp only [fderiv_fun_const, Pi.zero_apply, hz]

/-- The area covector in the pure height value direction gives the same
relative physical first variation in each chart containing the angular point. -/
theorem HasSimonGaugeModelGeometry.physicalHeightValueCovector_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ, Vec d)) (p : Point n) (hr : 0 < p.1) (hbU : b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p, x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p, y))
    (hηx : DifferentiableAt ℝ (fun z : Vec l => η (A.param i z)) x)
    (hηy : DifferentiableAt ℝ (fun z : Vec l => η (A.param j z)) y)
    (hregx : 0 < simonPhysicalFieldArea A v a b H p i x)
    (hregy : 0 < simonPhysicalFieldArea A v a b H p j y) :
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
      (simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x) =
    fderiv ℝ (simonAreaFirstJetDensity A v hk j y) (simonPhysicalFieldJet A a b H p j y)
      (simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p j y) := by
  let W : Point n → C(Γ, Vec d) := fun _ => η
  have hax : DifferentiableAt ℝ (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p, x) :=
    hηx.comp (p, x) (f := Prod.snd) differentiableAt_snd
  have hay : DifferentiableAt ℝ (fun z : Point n × Vec l => W z.1 (A.param j z.2)) (p, y) :=
    hηy.comp (p, y) (f := Prod.snd) differentiableAt_snd
  have ht (t : ℝ) : simonPhysicalFieldArea A v a b (H + t • W) p i x =
      simonPhysicalFieldArea A v a b (H + t • W) p j y := by
    apply hg.physicalFieldArea_eq_of_overlap hU hk a b (H + t • W) p hr hbU ha hb hx hy he
    · exact hHx.add (hax.const_smul t)
    · exact hHy.add (hay.const_smul t)
  have hi := hg.hasDerivAt_physicalFieldArea_eq_covector hU hk a 0 b 0 H W p i hr hx hbU ha
    (differentiableAt_const (0 : Vec d)) hb (differentiableAt_const (0 : linkDegreeOneSubspace A k))
    hHx hax hregx
  have hj := hg.hasDerivAt_physicalFieldArea_eq_covector hU hk a 0 b 0 H W p j hr hy hbU ha
    (differentiableAt_const (0 : Vec d)) hb (differentiableAt_const (0 : linkDegreeOneSubspace A k))
    hHy hay hregy
  simp only [smul_zero, add_zero, W, physicalFieldJet_constantHeight] at hi hj
  rw [funext ht] at hi
  exact hi.unique hj

end
end Schauder.Analyticity
