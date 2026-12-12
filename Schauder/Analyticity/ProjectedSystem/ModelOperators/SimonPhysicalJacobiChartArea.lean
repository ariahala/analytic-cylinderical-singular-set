import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTrialDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleAreaStationarity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonChartCoordinateVolume

/-! # The physical field area in the Euclidean charts of the stationary slice -/

namespace Schauder.Analyticity

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private fderiv_prod_apply_eq_add_fixed differentiableAt_fixed_left differentiableAt_fixed_right
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalSliceTangentVectors

set_option maxHeartbeats 1000000 in
/-- At positive radius the Euclidean Jacobian of the actual trial chart equals the
relative field area times the radial and angular reference volume factors. -/
theorem regularChartJacobian_eq_simonPhysicalFieldArea
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (hk : k = l+1) (i : Fin A.count) {z : Vec (k+n)} {p : Point n} {x : Vec l}
    (hz : simonEuclideanChartCoords n hk z = (p,x)) (hr : 0 < p.1) (hx : x ∈ (A.param i).source)
    (h : DifferentiableAt ℝ (simonTrialChart A v H (fun y => (a y,b y)) hk i) z) :
    regularChartJacobian (fderiv ℝ (simonTrialChart A v H (fun y => (a y,b y)) hk i) z) =
      p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det * simonPhysicalFieldArea A v a b H p i x := by
  let _ : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Point n × Vec l) := Prod.continuousSMul
  let T := simonEuclideanChartCoords n hk
  let e := (splitCoords d n).symm
  let G (y : Point n) := (a y,b y)
  let S (w : Point n × Vec l) := (simonSlicePoint v H G w.1 (A.param i w.2)).1
  let F (w : Point n × Vec l) := (S w,w.1.2)
  let Y (y : Point n) (θ : Γ) := (simonSlicePoint v H G y θ).1 - y.1 • θ.val
  let L := fderiv ℝ (simonTrialChart A v H G hk i) z
  let N := L.comp (simonEuclideanAngularDilation n hk p.1⁻¹)
  have hT : T z = (p,x) := hz
  have hback : T.symm (p,x) = z := T.symm_apply_eq.mpr hz.symm
  have hF : DifferentiableAt ℝ F (p,x) := by
    have h' := (splitCoords d n).differentiableAt.comp z h
    rw [← hback] at h'
    have h'' := h'.comp (p,x) T.symm.differentiableAt
    apply h''.congr_of_eventuallyEq
    filter_upwards with w
    simp only [Function.comp_apply,simonTrialChart,T.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply,G,F,S,T]
    rfl
  have hS : DifferentiableAt ℝ S (p,x) := hF.fst
  let B := fderiv ℝ (fun y => S (y,x)) p
  let C := fderiv ℝ (fun y => S (p,y)) x
  let θ := (A.param i x).val
  let Z := fderiv ℝ (fun y => (A.param i y).val) x
  have hbase := differentiableAt_fixed_right hS
  have hang := differentiableAt_fixed_left hS
  have htheta := ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt one_ne_zero
  have hYb (u : Point n) : fderiv ℝ (fun y => Y y (A.param i x)) p u = B u - u.1 • θ := by
    have hd := ((ContinuousLinearMap.fst ℝ ℝ (Vec n)).hasFDerivAt (x := p)).smul_const θ
    exact congrArg (fun M : Point n →L[ℝ] Vec d => M u) (hbase.hasFDerivAt.sub hd).fderiv
  have hYx (u : Vec l) : fderiv ℝ (Y p ∘ A.param i) x u = C u - p.1 • Z u :=
    congrArg (fun M : Vec l →L[ℝ] Vec d => M u) (hang.hasFDerivAt.sub (htheta.hasFDerivAt.const_smul p.1)).fderiv
  have hN (u : Point n) (w : Vec l) : N (T.symm (u,w)) = e (B u + p.1⁻¹ • C w,u.2) := by
    change fderiv ℝ ((e ∘ F) ∘ T) z (simonEuclideanAngularDilation n hk p.1⁻¹ (T.symm (u,w))) = _
    rw [T.comp_right_fderiv,e.comp_fderiv]
    change e (fderiv ℝ F (T z) (T (simonEuclideanAngularDilation n hk p.1⁻¹ (T.symm (u,w))))) = _
    rw [hT,simonEuclideanChartCoords_angularDilation_apply,T.apply_symm_apply]
    congr 1
    have hax := (ContinuousLinearMap.snd ℝ ℝ (Vec n)).hasFDerivAt.comp (p,x)
      (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).hasFDerivAt
    rw [show fderiv ℝ F (p,x) = _ from (hS.hasFDerivAt.prodMk hax).fderiv]
    change (fderiv ℝ S (p,x) (u,p.1⁻¹ • w),u.2) = _
    rw [fderiv_prod_apply_eq_add_fixed hS,map_smul]
  let frame (j : Fin (n+1) ⊕ Fin l) := simonModelBaseAngularFrame A i x j +
    simonHorizontalAccelerationFrame A Y p i x j
  have hframe : Sum.elim (fun j => N (T.symm (coordDir n j,0)))
      (fun j => N (T.symm (0,EuclideanSpace.single j 1))) = frame := by
    funext j
    cases j with
    | inl j =>
      change N (T.symm (coordDir n j,0)) = e ((coordDir n j).1 • θ,(coordDir n j).2) +
        e (fderiv ℝ (fun y => Y y (A.param i x)) p (coordDir n j),0)
      rw [hN,hYb,← map_add]
      simp
    | inr j =>
      let w := EuclideanSpace.single j (1:ℝ)
      change N (T.symm (0,w)) = e (Z w,0) + e (p.1⁻¹ • fderiv ℝ (Y p ∘ A.param i) x w,0)
      rw [hN,hYx,← map_add,smul_sub,inv_smul_smul₀ hr.ne']
      simp
  have hgram := regularChartJacobian_sq_eq_simonBaseAngularGram hk N
  change regularChartJacobian N ^ 2 = (Matrix.gram ℝ (Sum.elim _ _)).det at hgram
  rw [hframe] at hgram
  have hcomp : N.comp (simonEuclideanAngularDilation n hk p.1) = L := by
    ext w : 1
    change L (simonEuclideanAngularDilation n hk p.1⁻¹ (simonEuclideanAngularDilation n hk p.1 w)) = L w
    congr 1
    apply T.injective
    rw [simonEuclideanChartCoords_angularDilation_apply,simonEuclideanChartCoords_angularDilation_apply,
      smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hfac : regularChartJacobian L = p.1^l * regularChartJacobian N := by
    rw [← hcomp,regularChartJacobian_eq_normDet,regularChartJacobian_eq_normDet]
    change (N.toLinearMap ∘ₗ (simonEuclideanAngularDilation n hk p.1).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl,LinearMap.normDet_eq_norm_det,
      det_simonEuclideanAngularDilation,norm_pow,Real.norm_of_nonneg hr.le,mul_comm]
  change regularChartJacobian L = _ * (Real.sqrt (Matrix.gram ℝ frame).det / _)
  rw [hfac,← hgram,Real.sqrt_sq (show 0 ≤ regularChartJacobian N from Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne']


set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option cleanup.letToHave false in
/-- Smooth family geometry and differentiability of the three input fields give the
Jacobian identity wherever the current label lies in the family domain. -/
theorem HasSimonGaugeModelGeometry.regularChartJacobian_physicalFields
    {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set ↥(linkDegreeOneSubspace A k)}
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (hk : k = l+1) (i : Fin A.count) {z : Vec (k+n)} {p : Point n} {x : Vec l}
    (hz : simonEuclideanChartCoords n hk z = (p,x)) (hr : 0 < p.1) (hx : x ∈ (A.param i).source)
    (hbU : b p ∈ U) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hH : DifferentiableAt ℝ (fun w : Point n × Vec l => H w.1 (A.param i w.2)) (p,x)) :
    regularChartJacobian (fderiv ℝ (simonTrialChart A v H (fun y => (a y,b y)) hk i) z) =
      p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det * simonPhysicalFieldArea A v a b H p i x := by
  refine regularChartJacobian_eq_simonPhysicalFieldArea (A := A) (v := v) a b H hk i (z := z) (p := p) (x := x) hz hr hx ?_
  let _ : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Point n × Vec l) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  obtain ⟨_,_,_,_,hdir,htr,_⟩ := hg
  have hu := (hU.prod (A.param i).open_source).mem_nhds
    (show (b p,x) ∈ U ×ˢ (A.param i).source from ⟨hbU,hx⟩)
  have hpar : DifferentiableAt ℝ (fun w : Point n × Vec l => (b w.1,w.2)) (p,x) :=
    (hb.comp _ differentiableAt_fst).prodMk differentiableAt_snd
  have hdir' := (((hdir i).contDiffAt hu).differentiableAt (by simp)).comp (p,x) (f := fun w : Point n × Vec l => (b w.1,w.2)) hpar
  have htr' := (((htr i).contDiffAt hu).differentiableAt (by simp)).comp (p,x) (f := fun w : Point n × Vec l => (b w.1,w.2)) hpar
  let F (w : Point n × Vec l) := simonSlicePoint v H (fun y => (a y,b y)) w.1 (A.param i w.2)
  have hbase : DifferentiableAt ℝ (fun w : Point n × Vec l => a w.1) (p,x) :=
    ha.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hrj : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.1) (p,x) :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec n)).differentiableAt.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hyj : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.2) (p,x) :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec n)).differentiableAt.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hF := ((hbase.add (hrj.smul hdir')).add (htr'.clm_apply hH)).prodMk hyj
  change DifferentiableAt ℝ F (p,x) at hF
  let T := simonEuclideanChartCoords n hk
  let e := (splitCoords d n).symm
  change DifferentiableAt ℝ ((e ∘ F) ∘ T) z
  have hF' : DifferentiableAt ℝ F (T z) := hz ▸ hF
  exact (e.differentiableAt.comp (T z) (f := F) hF').comp z (f := T) T.differentiableAt

namespace SimonPhysicalSlice

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}
  (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
  {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
  (hg : HasSimonGaugeModelGeometry A hs k n U v)
  (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
  (δh : Point n → C(Γ,Vec d)) (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
  (hδh : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun w : Point n × Vec l => δh w.1 (A.param i w.2))
    ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
  (hδg : ContDiffOn ℝ ∞ δg (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ))

include E hU hg hb hδh hδg in
/-- The weighted field derivative is exactly the physical chart current evaluated
on the velocity of the simultaneous height and gauge variation. -/
theorem EmbeddedRegularSlice.weighted_physicalFieldArea_deriv_eq
    (i : Fin A.count) {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    let w := simonEuclideanChartCoords n hk z
    w.1.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) w.2).det *
      deriv (fun t : ℝ => simonPhysicalFieldArea A v
        (fun p => (P.gauge p).1 + t • (δg p).1) (fun p => (P.gauge p).2 + t • (δg p).2)
        (P.height + t • δh) w.1 i w.2) 0) =
    fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z)
      (fderiv ℝ (P.tripleVelocityChart hk i δh δg) z) := by
  intro w
  let f := P.tripleVariationChart hk i δh δg
  let L (t : ℝ) := fderiv ℝ (f t) z
  let J (t : ℝ) := simonPhysicalFieldArea A v (fun p => (P.gauge p).1 + t • (δg p).1)
    (fun p => (P.gauge p).2 + t • (δg p).2) (P.height + t • δh) w.1 i w.2
  have hF := P.contDiffAt_tripleVariationChart hk i δh δg hU hg hb (hδh i) hδg hz
  have hne : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (f t) z := by
    have haxis : Tendsto (fun t : ℝ => (t,z)) (𝓝 0) (𝓝 (0,z)) := (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [haxis ((hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with t ht
    change ContDiffAt ℝ 1 (Function.uncurry f) (t,z) at ht
    exact differentiableAt_fixed_left (ht.differentiableAt one_ne_zero)
  have he : (fun t => regularChartJacobian (L t)) =ᶠ[𝓝 0] fun t =>
      w.1.1^l * Real.sqrt (linkChartMetric (A.param i) w.2).det * J t := by
    filter_upwards [hne] with t ht
    exact regularChartJacobian_eq_simonPhysicalFieldArea _ _ _ hk i (p := w.1) (x := w.2) rfl hz.1.1.1 hz.2 ht
  have hL := P.hasDerivAt_fderiv_tripleVariationChart hk i δh δg hU hg hb (hδh i) hδg hz
  have hzero : L 0 = fderiv ℝ (P.euclideanLinkChart hk i) z := congrArg (fun m => fderiv ℝ m z)
    (P.tripleVariationChart_zero hk i δh δg)
  have hi := (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
  have hj : DifferentiableAt ℝ regularChartJacobian (L 0) := hzero ▸ (analyticAt_regularChartJacobian hi).differentiableAt
  have hd := hj.hasFDerivAt.comp_hasDerivAt 0 (f := L) hL
  change HasDerivAt (fun t => regularChartJacobian (L t)) _ 0 at hd
  change w.1.1^(k-1) * (_ * deriv J 0) = _
  rw [show k-1 = l by omega,← mul_assoc,← deriv_const_mul_field,← he.deriv_eq,hd.deriv,hzero]

include E hk hU hg hb hδh hδg in
/-- The actual physical field action on a precompact product patch vanishes on
the stationary slice for every supported simultaneous test. -/
theorem EmbeddedRegularSlice.simonPhysicalWeakAreaVariation_eq_zero
    (hM : IsMultiplicityOneStationary (k+n) M) (p₀ : SimonAnnularCenter n τ) {B K : Set (Point n)}
    (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K) (hKsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {C₀ : Set (SimonAnnularCenter n τ)} (hC : IsCompact C₀) (hCB : ∀ p ∈ C₀, p.val ∈ B)
    (hsupp : ∀ p : SimonAnnularCenter n τ, p ∉ C₀ → δg p.val = 0 ∧ δh p.val = 0) :
    simonPhysicalWeakAreaVariation A D v B (fun p => (P.gauge p).1) (fun p => (δg p).1)
      (fun p => (P.gauge p).2) (fun p => (δg p).2) P.height δh = 0 := by
  simp only [simonPhysicalWeakAreaVariation,mul_assoc]
  have hv := E.hasDerivAt_sum_precompact_tripleVariationArea hk hU hg hb δh δg hδh hδg hB.measurableSet hBK hK hKsub
  have hz := E.hasDerivAt_sum_precompact_tripleVariationArea_zero hk hU hg hb δh δg hδh hδg hM p₀ hB hBK hK hKsub hC hCB hsupp
  apply Eq.trans _ (hv.unique hz)
  apply Finset.sum_congr rfl
  intro j _
  let T := simonEuclideanChartCoords n hk
  rw [← (volumePreserving_simonEuclideanChartCoords n hk).setIntegral_preimage_emb
    T.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactIntegrationCell D hk hB.measurableSet j)
  intro z hzl
  exact E.weighted_physicalFieldArea_deriv_eq hk hU hg hb δh δg hδh hδg (D.index j)
    (show z ∈ simonEuclideanChartSource A n τ hk (D.index j) from ⟨hKsub (hBK hzl.1),hzl.2.1.1⟩)

end SimonPhysicalSlice
end
end Schauder.Analyticity
