import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorOverlap
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorPartition
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorRegularity
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceTrial

/-! # The angular partition formula for the physical height source term -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace LineDeriv Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

open private contDiffAt_partialJet_apply contDiffAt_smul_normed contDiffAt_amplitudeJet
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity
open private contDiffAt_simonPhysicalFieldJet_of_smooth from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private HasSimonGaugeModelGeometry.differentiableAt_highHeightTaylorCovector_zero
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorOverlap
open private simonCovariantHeightTaylor_testJet_eq_value_add_angular from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity
open private AnnularChartCover.continuous_of_core_pullback from Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint

set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 2200

private theorem contDiffAt_apply_fixed {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : X → E →L[ℝ] ℝ} {x : X} (hQ : ContDiffAt ℝ 1 Q x) (v : E) :
    ContDiffAt ℝ 1 (fun y => Q y v) x := by
  let evaluate : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change ContDiffAt ℝ 1 (evaluate ∘ Q) x
  exact evaluate.contDiff.contDiffAt.comp x hQ

private theorem HasSimonGaugeModelGeometry.contDiffAt_heightAmplitudeZeroColumn_model
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l +1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (u : SmoothNormalSection A) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Vec l => simonPhysicalAmplitudeChartCoefficient A v hk
      (z.1 • a) (z.1 • b) (z.1 • H) 0 0 (simonJacobiFixedField A u) 0 i p z.2) (0,x) := by
  let η := simonJacobiFixedField A u
  let G (x : Vec l) := simonPhysicalFieldJet A a b H p i x
  let z₀ : ℝ × Vec l := (0,x)
  let W (z : ℝ × Vec l) := (z.2,z.1 • G z.2)
  let T (z : ℝ × Vec l) := simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i z.2
  have hη (i : Fin A.count) : ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source :=
    contDiffOn_infty.mpr (u.property i)
  have hG : ContDiffAt ℝ ∞ G x := (contDiffAt_simonPhysicalFieldJet_of_smooth a b H p i x hp ha hb hH).comp x
    (contDiffAt_const.prodMk contDiffAt_id)
  have hG₂ : ContDiffAt ℝ ∞ (fun z : ℝ × Vec l => G z.2) z₀ :=
    hG.fun_comp z₀ (f := Prod.snd) contDiffAt_snd
  have hW : ContDiffAt ℝ ∞ W z₀ := contDiffAt_snd.prodMk
    (contDiffAt_smul_normed contDiffAt_fst hG₂)
  have hT : ContDiffAt ℝ ∞ T z₀ :=
    (contDiffAt_amplitudeJet (0 : Vec d) (0 : linkDegreeOneSubspace A k) η hη 0 p i hp hx).comp
      z₀ (f := fun z : ℝ × Vec l => (p,z.2)) (contDiffAt_const.prodMk contDiffAt_snd)
  have hD := hg.contDiffAt_simonAreaFirstJetDensity_chart_zero hU h₀ hv hk i (n := n) hx
  have hw : W z₀ = (x, (0 : 𝒥)) := congrArg (fun z : 𝒥 => (x,z)) (zero_smul ℝ (G x))
  have hCov := contDiffAt_partialJet_apply (fun x j => simonAreaFirstJetDensity A v hk i x j) hD hW hT hw
  have hμ : ContDiffAt ℝ ∞ (fun z : ℝ × Vec l => Real.sqrt (linkChartMetric (A.param i) z.2).det) z₀ :=
    ((contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds hx)).fun_comp z₀
      (f := Prod.snd) contDiffAt_snd
  have hWeight : ContDiffAt ℝ ∞
      (fun z : ℝ × Vec l => p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) z.2).det) z₀ :=
    contDiffAt_const.mul hμ
  apply (hWeight.mul hCov).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun z => ?_
  have he := simonPhysicalFieldJet_smul a b H z.1 p i z.2
  exact congrArg (fun j : 𝒥 => (p.1 ^ (k-1) * Real.sqrt (linkChartMetric (A.param i) z.2).det) *
    (fderiv ℝ (simonAreaFirstJetDensity A v hk i z.2) j) (T z)) he

private theorem HasSimonGaugeModelGeometry.contDiffAt_heightAmplitudeZeroColumn_trial
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l +1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hReg : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x))
    (u : SmoothNormalSection A) :
    ContDiffAt ℝ ∞ (fun x => simonPhysicalAmplitudeChartCoefficient A v hk
      a b H 0 0 (simonJacobiFixedField A u) 0 i p x) x := by
  let η := simonJacobiFixedField A u
  have hη (i : Fin A.count) : ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source :=
    contDiffOn_infty.mpr (u.property i)
  have hQ := hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk a b H p i hp hx hbU ha hb hH hReg
  have htest := contDiffAt_amplitudeJet (0 : Vec d) (0 : linkDegreeOneSubspace A k) η hη 0 p i hp hx
  have hpair := (hQ.clm_apply htest).comp x (f := fun x => (p,x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hμ : ContDiffAt ℝ ∞ (fun y => Real.sqrt (linkChartMetric (A.param i) y).det) x :=
    (contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds hx)
  have hWeight : ContDiffAt ℝ ∞ (fun y => p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) y).det) x :=
    contDiffAt_const.mul hμ
  exact hWeight.mul hpair

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Taylor remainder of the normalized physical zero column is the
height-value remainder minus the ordinary angular divergence on the smooth
partition. Each chart integrand is integrable on its open core. -/
theorem HasSimonGaugeModelGeometry.highEulerHeightValueAmplitude_taylor_eq_partition
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l +1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param (D.index i) z.2)) (p,x))
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A a b H p (D.index i) x))
    (u : SmoothNormalSection A) :
    let C (t : ℝ) := simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H)
      0 0 (simonJacobiFixedField A u) 0 p / p.1 ^ (k - 2)
    let R (i : Fin D.count) (x : Vec l) :=
      let θ := A.param (D.index i) x
      let η := (u.val θ).val
      let z := simonTranslationCovariantTrialJet A a b H p (D.index i) x
      D.angularAdjointPartition i θ * (simonHighHeightValueRemainder v hk (D.index i) x z η -
        ⟪WithLp.toLp 2 (fun c : Fin d => simonHighAngularDivergenceRemainder v hk a b H p (D.index i) c x), η⟫_ℝ)
    (C 1 - C 0 - deriv C 0 = ∑ i, ∫ x in ball (D.center i) (D.radius i), R i x) ∧
    ∀ i, IntegrableOn (R i) (ball (D.center i) (D.radius i)) := by
  intro C R
  let e (i : Fin D.count) := A.param (D.index i)
  let L (i : Fin D.count) := closedBall (D.center i) (D.radius i)
  let S (i : Fin D.count) := ball (D.center i) (D.radius i)
  let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (e i) x).det
  let J (i : Fin D.count) (x : Vec l) : 𝒥 → (𝒥 →L[ℝ] ℝ) :=
    fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
  let z (i : Fin D.count) (x : Vec l) : 𝒥 := simonTranslationCovariantTrialJet A a b H p (D.index i) x
  let Q (i : Fin D.count) (x : Vec l) : 𝒥 →L[ℝ] ℝ :=
    J i x (z i x) - J i x 0 - fderiv ℝ (J i x) 0 (z i x)
  let g (u : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) := Q i x (simonCovariantHeightTestJet A u (D.index i) x)
  let W (u : SmoothNormalSection A) := simonPrecompactAngularFunction D (g u)
  let V (i : Fin D.count) (x : Vec l) : Vec d →L[ℝ] ℝ :=
    μ i x • (Q i x).comp simonAreaDividedHeightSlot.toContinuousLinearMap
  let F (i : Fin D.count) (c : Fin d) (j : Fin l) (x : Vec l) :=
    simonHighAngularFluxRemainder v hk (D.index i) x (z i x) j c
  have hSrc (i : Fin D.count) : L i ⊆ (e i).source := closedBall_subset_simonAngularSource D i
  have hμ (i : Fin D.count) (x : Vec l) (hx : x ∈ L i) : ContDiffAt ℝ ∞ (μ i) x :=
    (contDiffOn_chartDensity A (D.index i)).contDiffAt ((e i).open_source.mem_nhds (hSrc i hx))
  have hQ (i : Fin D.count) (x : Vec l) (hx : x ∈ L i) :
      ContDiffAt ℝ ∞ (fun y : Vec l => (Q i y : 𝒥 →L[ℝ] ℝ)) x :=
    hg.contDiffAt_highHeightTaylorCovector hU h₀ hv hk a b H p hp hbU ha hb
      (D.index i) (hSrc i hx) (hH i x hx) (hReg i x hx)
  let slot : Vec d →L[ℝ] 𝒥 := simonAreaDividedHeightSlot.toContinuousLinearMap
  have hRestrict : Continuous (fun q : 𝒥 →L[ℝ] ℝ => q.comp slot) :=
    continuous_id.clm_comp_const slot
  have hV (i : Fin D.count) : ContinuousOn (V i) (L i) := by
    intro x hx
    have hSlot : ContinuousAt (fun y => (Q i y).comp slot) x := hRestrict.continuousAt.comp (hQ i x hx).continuousAt
    exact ((hμ i x hx).continuousAt.smul hSlot).continuousWithinAt
  have hF (i : Fin D.count) (c : Fin d) (j : Fin l) (x : Vec l) (hx : x ∈ L i) :
      ContDiffAt ℝ 1 (F i c j) x := by
    change ContDiffAt ℝ 1 (fun y => simonAngularFluxComponent A (D.index i) y (Q i y) j c) x
    simp_rw [simonAngularFluxComponent_eq_sum]
    apply ContDiffAt.sum
    intro d' _
    have hp : ContDiffAt ℝ 1 (fun y => ((sphericalNormalFiber Γ (e i y)).starProjection
        (EuclideanSpace.single c 1)) d') x :=
      (EuclideanSpace.proj d' : Vec d →L[ℝ] ℝ).contDiff.contDiffAt.comp x
        ((A.contDiffAt_sphericalNormalProjection hs (hSrc i hx) 1).clm_apply
          (contDiffAt_const (c := EuclideanSpace.single c 1)))
    have hW : ContDiffAt ℝ 1 (simonAngularFluxWeight A (D.index i) · c d') x :=
      ((hμ i x hx).of_le (by simp)).mul hp
    let direction : 𝒥 := simonAngularFluxDirection j d'
    have hEval : ContDiffAt ℝ 1 (fun y => Q i y direction) x :=
      contDiffAt_apply_fixed ((hQ i x hx).of_le (by simp)) direction
    exact hW.mul hEval
  have hCompat (u : SmoothNormalSection A) (i j : Fin D.count) (x y : Vec l) (hx : x ∈ L i) (hy : y ∈ L j)
      (he : e i x = e j y) : g u i x = g u j y :=
    hg.highHeightTaylorCovector_pairing_eq_of_overlap hU h₀ hv hk hk₂ a b H p hp hbU
      (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
      (hSrc i hx) (hSrc j hy) he ((hH i x hx).differentiableAt (by simp))
      ((hH j y hy).differentiableAt (by simp)) (hReg i x hx) (hReg j y hy) u
  have hEval (u : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) (hx : x ∈ L i) :
      W u (e i x) = g u i x :=
    simonPrecompactAngularFunction_param_of_core_compatible D (g u) (hCompat u) i x hx
  have hSplit (u : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) (hx : x ∈ L i) :
      μ i x * g u i x = V i x (u.val (e i x)).val + AnnularChartCover.chartAngularTestPairing (D.index i) (F i) u x := by
    let η (y : Vec l) := (u.val (e i y)).val
    have h := simonCovariantHeightTaylor_testJet_eq_value_add_angular v hk (D.index i) x u (z i x)
    have hη : DifferentiableAt ℝ η x :=
      ((u.property (D.index i) 1).contDiffAt ((e i).open_source.mem_nhds (hSrc i hx))).differentiableAt (by simp)
    have hPr (c : Fin d) (j : Fin l) :
        fderiv ℝ (fun y => η y c) x (EuclideanSpace.single j 1) =
          (fderiv ℝ η x (EuclideanSpace.single j 1)) c := by
      let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj c
      have hCompose : fderiv ℝ (proj ∘ η) x = proj.comp (fderiv ℝ η x) := proj.fderiv_comp_left hη
      exact congrArg (fun L : Vec l →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hCompose
    refine h.trans (congrArg (V i x (η x) + ·) ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => congrArg (· * F i c j x) (hPr c j).symm
  have hW (u : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) (hx : x ∈ S i) :
      μ i x * W u (e i x) = V i x (u.val (e i x)).val + AnnularChartCover.chartAngularTestPairing (D.index i) (F i) u x :=
    (congrArg (μ i x * ·) (hEval u i x (ball_subset_closedBall hx))).trans (hSplit u i x (ball_subset_closedBall hx))
  have hWc : Continuous (W u) := by
    apply AnnularChartCover.continuous_of_core_pullback D
    intro i x hx
    let η (y : Vec l) := (u.val (e i y)).val
    have hx' := ball_subset_closedBall hx
    have hsrc := hSrc i hx'
    have hη : ContDiffAt ℝ 1 η x := (u.property (D.index i) 1).contDiffAt ((e i).open_source.mem_nhds hsrc)
    have hP := (A.contDiffAt_sphericalNormalProjection hs hsrc 1).continuousAt
    have htest : ContinuousAt (simonCovariantHeightTestJet (k := k) (n := n) A u (D.index i)) x :=
      (simonAreaDividedHeightSlot.continuous.continuousAt.comp hη.continuousAt).add
        (simonAreaAngularGradientSlot.continuous.continuousAt.comp (hP.clm_comp (hη.continuousAt_fderiv (by simp))))
    have hc := (((hQ i x hx').continuousAt.clm_apply htest).continuousWithinAt : ContinuousWithinAt (g u i) (S i) x)
    exact hc.congr (fun y hy => hEval u i y (ball_subset_closedBall hy)) (hEval u i x hx')
  have hModel i x (hx : x ∈ L i) := (contDiffAt_heightAmplitudeZeroColumn_model hg hU h₀ hv hk a b H p hp ha hb
    (D.index i) (hSrc i hx) (hH i x hx) u).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hTrial (i : Fin D.count) : ContinuousOn (fun x => simonPhysicalAmplitudeChartCoefficient A v hk
      a b H 0 0 (simonJacobiFixedField A u) 0 (D.index i) p x) (L i) := fun x hx =>
    (contDiffAt_heightAmplitudeZeroColumn_trial hg hU hk a b H p hp hbU ha hb (D.index i) (hSrc i hx)
      (hH i x hx) (hReg i x hx) u).continuousAt.continuousWithinAt
  have hZero := highEulerHeightValueAmplitude_taylor_eq_sum_cells hs v hk hk₂ D a b H p hp u
    hModel hTrial (fun i x hx => HasSimonGaugeModelGeometry.differentiableAt_highHeightTaylorCovector_zero
      hg hU h₀ hv hk (D.index i) (hSrc i hx))
  have hLink : C 1 - C 0 - deriv C 0 = ∫ θ, W u θ ∂A.riemannianVolume := by
    refine hZero.trans ((D.integral_eq_sum_cells_of_continuous (W u) hWc).trans ?_).symm
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
    intro x hx
    have hx' := simonPrecompactAngularCell_subset_closedBall D i hx
    exact (congrArg (μ i x * ·) (hEval u i x hx')).trans
      (simonCovariantHeightTaylor_testJet_eq_value_add_angular v hk (D.index i) x u (z i x))
  obtain ⟨hPart,hInt⟩ := D.integral_heightValueAngularPairing_eq_partition W V F hV hF hW u
  let R' (i : Fin D.count) (x : Vec l) :=
    D.angularAdjointPartition i (e i x) * (V i x (u.val (e i x)).val -
      ∑ c : Fin d, (u.val (e i x)).val c * ∑ j : Fin l, fderiv ℝ (F i c j) x (EuclideanSpace.single j 1))
  have hEq (i : Fin D.count) (x : Vec l) (hx : x ∈ S i) : R' i x = R i x := by
    have hD (c : Fin d) (j : Fin l) :
        lineDeriv ℝ (F i c j) x (EuclideanSpace.single j 1) = fderiv ℝ (F i c j) x (EuclideanSpace.single j 1) :=
      ((hF i c j x (ball_subset_closedBall hx)).differentiableAt (by simp)).lineDeriv_eq_fderiv
    let η := (u.val (e i x)).val
    let f (c : Fin d) := simonHighAngularDivergenceRemainder v hk a b H p (D.index i) c x
    have hcomp (c : Fin d) : f c = ∑ j : Fin l, fderiv ℝ (F i c j) x (EuclideanSpace.single j 1) :=
      Finset.sum_congr rfl fun j _ => hD c j
    have hinner : ∑ c, η c * (∑ j : Fin l, fderiv ℝ (F i c j) x (EuclideanSpace.single j 1)) =
        ⟪WithLp.toLp 2 f, η⟫_ℝ := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hcomp c]
      ring
    exact congrArg (fun f' => D.angularAdjointPartition i (e i x) * (V i x η - f')) hinner
  refine ⟨hLink.trans (hPart.trans ?_), ?_⟩
  · exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun measurableSet_ball (hEq i)
  · exact fun i => (hInt i).congr_fun (hEq i) measurableSet_ball

end
end Schauder.Analyticity
