import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceBaseTaylorIdentity

/-! # Chart agreement of the physical high base height current -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {K : Set (Point n)}

private theorem smul_zero_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t : ℝ) : t • (0 : X →L[ℝ] Y) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [zero_apply, smul_zero]

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized base current agrees across chart overlaps. A scalar base
amplitude vanishing at the chosen point realizes just its gradient column. -/
theorem HasSimonGaugeModelGeometry.heightBaseCurrent_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (j : Fin (n + 1)) (w : Vec d) (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i₁ i₂ : Fin A.count} {x₁ x₂ : Vec l}
    (hx₁ : x₁ ∈ (A.param i₁).source) (hx₂ : x₂ ∈ (A.param i₂).source)
    (he : A.param i₁ x₁ = A.param i₂ x₂)
    (hH₁ : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i₁ z.2)) (p, x₁))
    (hH₂ : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i₂ z.2)) (p, x₂))
    (hreg₁ : 0 < simonPhysicalFieldArea A v a b H p i₁ x₁)
    (hreg₂ : 0 < simonPhysicalFieldArea A v a b H p i₂ x₂) :
    simonCovariantHeightBaseCurrent A v hk a b H j i₁ p x₁ w =
      simonCovariantHeightBaseCurrent A v hk a b H j i₂ p x₂ w := by
  let L := simonBaseCoordinate n j
  let φ (q : Point n) := L q - L p
  let wC := ContinuousMap.const Γ w
  let W (q : Point n) := φ q • wC
  have hφ : HasFDerivAt φ L p := L.hasFDerivAt.sub_const (L p)
  have hW (i : Fin A.count) (x : Vec l) :
      DifferentiableAt ℝ (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p, x) := by
    change DifferentiableAt ℝ (fun z : Point n × Vec l => φ z.1 • w) (p, x)
    have hcomp : DifferentiableAt ℝ (fun z : Point n × Vec l => φ z.1) (p, x) :=
      hφ.differentiableAt.comp (p,x) (f := Prod.fst) differentiableAt_fst
    exact hcomp.smul_const w
  have hI (i : Fin A.count) (x : Vec l) :
      simonPhysicalFieldJet A (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k)
        W p i x = simonAreaBaseHeightGradientSlot (L.smulRight w) := by
    have hφp : φ p = 0 := sub_self _
    have hb0 : p.1 • (0 : Point n →L[ℝ] linkDegreeOneSubspace A k) = 0 := smul_zero_clm p.1
    have hx0 : p.1⁻¹ • (0 : Vec l →L[ℝ] Vec d) = 0 := smul_zero_clm p.1⁻¹
    change (0, fderiv ℝ (fun _ : Point n => (0 : Vec d)) p,
      p.1 • fderiv ℝ (fun _ : Point n => (0 : linkDegreeOneSubspace A k)) p,
      p.1⁻¹ • (φ p • w), fderiv ℝ (fun q => φ q • w) p,
      p.1⁻¹ • fderiv ℝ (fun _ : Vec l => φ p • w) x) = _
    rw [hφp, (hφ.smul_const w).fderiv]
    simp only [fderiv_const_apply, zero_smul, smul_zero, hb0, hx0]
    rfl
  have heq (t : ℝ) : simonPhysicalFieldArea A v a b (H + t • W) p i₁ x₁ =
      simonPhysicalFieldArea A v a b (H + t • W) p i₂ x₂ := by
    apply hg.physicalFieldArea_eq_of_overlap hU hk a b (H + t • W) p hp hbU ha hb hx₁ hx₂ he
    · exact hH₁.add ((hW i₁ x₁).const_smul t)
    · exact hH₂.add ((hW i₂ x₂).const_smul t)
  have hleft := hg.hasDerivAt_physicalFieldArea_eq_covector hU hk a 0 b 0 H W p i₁ hp hx₁ hbU ha
    (differentiableAt_const (0 : Vec d)) hb (differentiableAt_const (0 : linkDegreeOneSubspace A k))
    hH₁ (hW i₁ x₁) hreg₁
  have hright := hg.hasDerivAt_physicalFieldArea_eq_covector hU hk a 0 b 0 H W p i₂ hp hx₂ hbU ha
    (differentiableAt_const (0 : Vec d)) hb (differentiableAt_const (0 : linkDegreeOneSubspace A k))
    hH₂ (hW i₂ x₂) hreg₂
  simp only [smul_zero, add_zero, hI] at hleft hright
  rw [funext heq] at hleft
  rw [simonCovariantHeightBaseCurrent_eq_raw, simonCovariantHeightBaseCurrent_eq_raw]
  exact hleft.unique hright

open private contDiffAt_testFieldJet contDiffAt_smul_normed
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxRecDepth 1800 in
private theorem HasSimonGaugeModelGeometry.eventually_scaledTrialRegularAtChart
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (u : SimonCompactJacobiTest A hs k K) (t₀ : ℝ) (p : Point n) (hp : 0 < p.1) (htU : t₀ • u.label p ∈ U)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hReg : 0 < simonAreaFirstJetDensity A v hk i x
      (simonPhysicalFieldJet A (t₀ • u.translation) (t₀ • u.label) (t₀ • u.field) p i x)) :
    ∀ᶠ z : ℝ × Point n in 𝓝 (t₀,p), 0 < z.2.1 ∧ z.1 • u.label z.2 ∈ U ∧
      0 < simonPhysicalFieldArea A v (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) z.2 i x := by
  let J (q : Point n) := simonPhysicalFieldJet A u.translation u.label u.field q i x
  let T (z : ℝ × Point n) := (x,z.1 • J z.2)
  have hJ : ContDiffAt ℝ ∞ J p := (contDiffAt_testFieldJet u p i hp hx).comp p
    (f := fun q : Point n => (q,x)) (contDiffAt_id.prodMk contDiffAt_const)
  have hT : ContDiffAt ℝ ∞ T (t₀,p) := contDiffAt_const.prodMk (contDiffAt_smul_normed
    contDiffAt_fst (hJ.comp (t₀,p) (f := Prod.snd) contDiffAt_snd))
  have hPos : 0 < simonAreaFirstJetDensity A v hk i x (t₀ • J p) := by
    rw [simonPhysicalFieldJet_smul] at hReg
    exact hReg
  have hArea := hg.contDiffAt_simonAreaFirstJetDensity_chart_of_pos hU hk i hx (t₀ • J p) htU hPos
  have hP : ContinuousAt (fun z : ℝ × Point n => simonAreaFirstJetDensity A v hk i x (z.1 • J z.2)) (t₀,p) := by
    change ContinuousAt ((fun z : Vec l × SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l =>
      simonAreaFirstJetDensity A v hk i z.1 z.2) ∘ T) (t₀,p)
    exact (hArea.comp (t₀,p) hT).continuousAt
  have hTlabel : ContinuousAt (fun z : ℝ × Point n => z.1 • u.label z.2) (t₀,p) :=
    continuousAt_fst.smul (u.smoothLabel.continuous.continuousAt.comp continuousAt_snd)
  have hp' : p.1 ∈ Ioi (0 : ℝ) := hp
  have hPos' : simonAreaFirstJetDensity A v hk i x (t₀ • J p) ∈ Ioi (0 : ℝ) := hPos
  filter_upwards [continuousAt_snd.fst.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp'),
    hTlabel.preimage_mem_nhds (hU.mem_nhds htU), hP.preimage_mem_nhds (isOpen_Ioi.mem_nhds hPos')]
    with z hz hLbl hR
  change 0 < z.2.1 at hz
  change z.1 • u.label z.2 ∈ U at hLbl
  change 0 < simonAreaFirstJetDensity A v hk i x (z.1 • J z.2) at hR
  have hH := (u.smoothHeight i).contDiffAt
    ((isOpen_univ.prod (A.param i).open_source).mem_nhds (show (z.2,x) ∈ univ ×ˢ (A.param i).source from ⟨mem_univ _,hx⟩))
  have hA := (u.smoothTranslation.differentiable (by simp) z.2).const_smul z.1
  have hB := (u.smoothLabel.differentiable (by simp) z.2).const_smul z.1
  refine ⟨hz, hLbl, ?_⟩
  rw [hg.simonPhysicalFieldArea_eq_jetDensity hU hk (z.1 • u.translation) (z.1 • u.label)
    (z.1 • u.field) z.2 i hz hx hLbl hA hB ((hH.differentiableAt (by simp)).const_smul z.1),
    simonPhysicalFieldJet_smul]
  exact hR

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two normalized currents agree on a joint amplitude and base
neighborhood of any regular point in the chart overlap. -/
theorem HasSimonGaugeModelGeometry.eventually_heightBaseCurrent_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (u : SimonCompactJacobiTest A hs k K) (j : Fin (n + 1)) (w : Vec d)
    (t₀ : ℝ) (p : Point n) (hp : 0 < p.1) (htU : t₀ • u.label p ∈ U)
    {i₁ i₂ : Fin A.count} {x₁ x₂ : Vec l} (hx₁ : x₁ ∈ (A.param i₁).source) (hx₂ : x₂ ∈ (A.param i₂).source)
    (he : A.param i₁ x₁ = A.param i₂ x₂)
    (hReg₁ : 0 < simonAreaFirstJetDensity A v hk i₁ x₁
      (simonPhysicalFieldJet A (t₀ • u.translation) (t₀ • u.label) (t₀ • u.field) p i₁ x₁))
    (hReg₂ : 0 < simonAreaFirstJetDensity A v hk i₂ x₂
      (simonPhysicalFieldJet A (t₀ • u.translation) (t₀ • u.label) (t₀ • u.field) p i₂ x₂)) :
    ∀ᶠ z : ℝ × Point n in 𝓝 (t₀,p), simonCovariantHeightBaseCurrent A v hk
      (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) j i₁ z.2 x₁ w =
      simonCovariantHeightBaseCurrent A v hk (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) j i₂ z.2 x₂ w := by
  filter_upwards [hg.eventually_scaledTrialRegularAtChart hU hk u t₀ p hp htU i₁ hx₁ hReg₁,
    hg.eventually_scaledTrialRegularAtChart hU hk u t₀ p hp htU i₂ hx₂ hReg₂] with z h₁ h₂
  have hH (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      DifferentiableAt ℝ (fun y : Point n × Vec l => u.field y.1 (A.param i y.2)) (z.2,x) :=
    ((u.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
      (show (z.2,x) ∈ univ ×ˢ (A.param i).source from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
  exact hg.heightBaseCurrent_eq_of_overlap hU hk (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field)
    j w z.2 h₁.1 h₁.2.1 ((u.smoothTranslation.differentiable (by simp) z.2).const_smul z.1)
    ((u.smoothLabel.differentiable (by simp) z.2).const_smul z.1) hx₁ hx₂ he
    ((hH i₁ x₁ hx₁).const_smul z.1) ((hH i₂ x₂ hx₂).const_smul z.1) h₁.2.2 h₂.2.2

open private HasSimonGaugeModelGeometry.differentiableAt_covariantCovector_zero
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceBaseTaylorIdentity
open private zero_fieldJet from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem HasSimonGaugeModelGeometry.baseCurrentRemainder_div_density
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (u : SimonCompactJacobiTest A hs k K) (j : Fin (n + 1)) (w : Vec d)
    (q : Point n) (hq : 0 < q.1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    let C (t : ℝ) := simonCovariantHeightBaseCurrent A v hk (t • u.translation) (t • u.label) (t • u.field) j i q x w
    simonHighBaseCurrentRemainder v hk j i x (simonTranslationCovariantTrialJet A u.translation u.label
      u.field q i x) w / Real.sqrt (linkChartMetric (A.param i) x).det = C 1 - C 0 - deriv C 0 := by
  intro C
  let ηC := ContinuousMap.const Γ w
  let F (t : ℝ) := simonPhysicalAmplitudeChartCoefficient A v hk (t • u.translation) (t • u.label) (t • u.field)
    0 0 ηC j.succ i q x
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let M := simonHighBaseCurrentRemainder v hk j i x (simonTranslationCovariantTrialJet A u.translation u.label
    u.field q i x) w
  have hpos : 0 < μ := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have hJ := HasSimonGaugeModelGeometry.differentiableAt_covariantCovector_zero hg hU h₀ hv hk i hx
  have hTaylor : F 1 - F 0 - deriv F 0 = q.1 ^ (k - 1) * M :=
    simonPhysicalAmplitudeChartCoefficient_height_succ_taylorRemainder A v hk u.translation u.label u.field
      ηC j i q x hJ
  have hF : F = fun t => (q.1 ^ (k - 1) * μ) * C t := by
    funext t
    change simonPhysicalAmplitudeChartCoefficient A v hk (t • u.translation) (t • u.label) (t • u.field)
      0 0 ηC j.succ i q x = _
    rw [simonPhysicalAmplitudeChartCoefficient_height_succ_eq]
    exact (mul_assoc _ _ _).symm
  rw [hF, deriv_const_mul_field] at hTaylor
  apply (div_eq_iff hpos.ne').mpr
  apply mul_left_cancel₀ (pow_ne_zero _ hq.ne')
  calc
    q.1 ^ (k - 1) * M = (q.1 ^ (k - 1) * μ) * C 1 - (q.1 ^ (k - 1) * μ) * C 0 -
        (q.1 ^ (k - 1) * μ) * deriv C 0 := hTaylor.symm
    _ = _ := by ring

private theorem dirDeriv_div_const (e p : Point n) (f : Point n → ℝ) (c : ℝ) :
    dirDeriv e (fun q => f q / c) p = dirDeriv e f p / c := by
  have he : (fun q => f q / c) = c⁻¹ • f := by
    funext q
    change f q / c = c⁻¹ * f q
    rw [div_eq_mul_inv, mul_comm]
  rw [he, dirDeriv, fderiv_const_smul_field]
  change c⁻¹ * ((fderiv ℝ f p) e) = ((fderiv ℝ f p) e) / c
  rw [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxRecDepth 2300 in
/-- The volume-normalized Taylor base divergence pairs with the same test
value on either chart containing a regular trial point. -/
theorem HasSimonGaugeModelGeometry.highBaseDivergenceRemainder_div_density_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (u : SimonCompactJacobiTest A hs k K) (w : Vec d) (p : Point n) (hp : 0 < p.1)
    (hlabel : u.label p ∈ U) {i₁ i₂ : Fin A.count} {x₁ x₂ : Vec l}
    (hx₁ : x₁ ∈ (A.param i₁).source) (hx₂ : x₂ ∈ (A.param i₂).source) (he : A.param i₁ x₁ = A.param i₂ x₂)
    (hReg₁ : 0 < simonAreaFirstJetDensity A v hk i₁ x₁
      (simonPhysicalFieldJet A u.translation u.label u.field p i₁ x₁))
    (hReg₂ : 0 < simonAreaFirstJetDensity A v hk i₂ x₂
      (simonPhysicalFieldJet A u.translation u.label u.field p i₂ x₂)) :
    simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p i₁ x₁ w /
        Real.sqrt (linkChartMetric (A.param i₁) x₁).det =
      simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p i₂ x₂ w /
        Real.sqrt (linkChartMetric (A.param i₂) x₂).det := by
  let C (i : Fin A.count) (x : Vec l) (j : Fin (n + 1)) (t : ℝ) (q : Point n) :=
    simonCovariantHeightBaseCurrent A v hk (t • u.translation) (t • u.label) (t • u.field) j i q x w
  let M (i : Fin A.count) (x : Vec l) (j : Fin (n + 1)) (q : Point n) :=
    simonHighBaseCurrentRemainder v hk j i x (simonTranslationCovariantTrialJet A u.translation u.label
      u.field q i x) w / Real.sqrt (linkChartMetric (A.param i) x).det
  have h0Label : (0 : ℝ) • u.label p ∈ U := by simpa only [zero_smul] using h₀
  have h1Label : (1 : ℝ) • u.label p ∈ U := by simpa only [one_smul] using hlabel
  have hReg₀ (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      0 < simonAreaFirstJetDensity A v hk i x
        (simonPhysicalFieldJet A ((0 : ℝ) • u.translation) ((0 : ℝ) • u.label) ((0 : ℝ) • u.field) p i x) := by
    have hZ : (0 : ℝ) • u.field = 0 := by
      funext q
      apply ContinuousMap.ext
      intro θ
      change (0 : ℝ) • (u.field q θ) = 0
      exact zero_smul ℝ _
    rw [hZ, zero_smul, zero_smul, zero_fieldJet, simonAreaFirstJetDensity_zero hs v hv n hk i hx]
    exact zero_lt_one
  have hM (j : Fin (n + 1)) : (M i₁ x₁ j) =ᶠ[𝓝 p] M i₂ x₂ j := by
    have h1 := hg.eventually_heightBaseCurrent_eq_of_overlap hU hk u j w 1 p hp h1Label hx₁ hx₂ he
      (by simpa only [one_smul] using hReg₁) (by simpa only [one_smul] using hReg₂)
    have h0 := hg.eventually_heightBaseCurrent_eq_of_overlap hU hk u j w 0 p hp h0Label hx₁ hx₂ he
      (hReg₀ i₁ x₁ hx₁) (hReg₀ i₂ x₂ hx₂)
    have h1' : ∀ᶠ q in 𝓝 p, C i₁ x₁ j 1 q = C i₂ x₂ j 1 q :=
      (continuousAt_const.prodMk continuousAt_id).tendsto h1
    have h0' : ∀ᶠ q in 𝓝 p, (fun t => C i₁ x₁ j t q) =ᶠ[𝓝 (0 : ℝ)] fun t => C i₂ x₂ j t q := by
      have hswap : ContinuousAt (fun z : Point n × ℝ => (z.2,z.1)) (p,0) :=
        continuousAt_snd.prodMk continuousAt_fst
      have heq : ∀ᶠ z : Point n × ℝ in 𝓝 (p,0), C i₁ x₁ j z.2 z.1 = C i₂ x₂ j z.2 z.1 :=
        hswap.tendsto h0
      rw [nhds_prod_eq] at heq
      exact heq.curry
    have hp' : p.1 ∈ Ioi (0 : ℝ) := hp
    filter_upwards [h1', h0', continuousAt_fst.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp')] with q hq₁ hq₀ hq
    change 0 < q.1 at hq
    have hz : C i₁ x₁ j 0 q = C i₂ x₂ j 0 q := hq₀.self_of_nhds
    exact (hg.baseCurrentRemainder_div_density hU h₀ hv hk u j w q hq i₁ hx₁).trans
      ((by rw [hq₁, hz, hq₀.deriv_eq] : C i₁ x₁ j 1 q - C i₁ x₁ j 0 q -
        deriv (fun t => C i₁ x₁ j t q) 0 = C i₂ x₂ j 1 q - C i₂ x₂ j 0 q - deriv (fun t => C i₂ x₂ j t q) 0).trans
        (hg.baseCurrentRemainder_div_density hU h₀ hv hk u j w q hq i₂ hx₂).symm)
  have hDiv (i : Fin A.count) (x : Vec l) :
      simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p i x w /
        Real.sqrt (linkChartMetric (A.param i) x).det =
        ((k - 1 : ℕ) : ℝ) * M i x 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (M i x j) p := by
    unfold simonHighBaseDivergenceRemainder
    simp only [M, dirDeriv_div_const]
    rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
  have hDir (j : Fin (n + 1)) : dirDeriv (coordDir n j) (M i₁ x₁ j) p =
      dirDeriv (coordDir n j) (M i₂ x₂ j) p :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hM j).fderiv_eq
  rw [hDiv i₁ x₁, hDiv i₂ x₂, (hM 0).self_of_nhds]
  simp_rw [hDir]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The physical base Taylor remainder is the smooth-partition pairing of the
modeled base divergence against the smooth height test. -/
theorem HasSimonGaugeModelGeometry.highEulerBaseDivergence_taylorRemainder_eq_partition_of_regular
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A) (p : Point n) (hp : 0 < p.1)
    (hlabel : u.label p ∈ U)
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A u.translation u.label u.field p (D.index i) x)) :
    letI := A.chartedSpace
    let R (i : Fin D.count) (x : Vec l) := simonHighBaseDivergenceRemainder v hk u.translation u.label u.field
      p (D.index i) x ((η.val (A.param (D.index i) x)).val)
    let B (t : ℝ) := (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
      (t • u.translation) (t • u.label) (t • u.field) 0 0 (simonJacobiFixedField A η) j.succ) p) / p.1 ^ (k - 2)
    (B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in ball (D.center i) (D.radius i),
      D.angularAdjointPartition i (A.param (D.index i) x) * R i x) ∧
      ∀ i, IntegrableOn (fun x => D.angularAdjointPartition i (A.param (D.index i) x) * R i x)
        (ball (D.center i) (D.radius i)) := by
  let _ := A.chartedSpace
  intro R B
  constructor
  · refine hg.highEulerBaseDivergence_taylorRemainder_eq_partition hU h₀ hv hk hk₂ D u η p hp hlabel hReg ?_
    intro i j x y hx hy he
    have h := hg.highBaseDivergenceRemainder_div_density_eq_of_overlap hU h₀ hv hk u
      ((η.val (A.param (D.index i) x)).val) p hp hlabel (closedBall_subset_simonAngularSource D i hx)
      (closedBall_subset_simonAngularSource D j hy) he (hReg i x hx) (hReg j y hy)
    have hη : (η.val (A.param (D.index i) x)).val = (η.val (A.param (D.index j) y)).val :=
      congrArg (fun θ : Γ => (η.val θ).val) he
    rw [hη] at h
    simpa only [← hη] using h
  · intro i
    have hR := (hg.highEulerBaseDivergence_taylorRemainder_cells_continuousOn hU h₀ hv hk hk₂ D u η p hp hlabel hReg).2 i
    have hρ := (D.angularAdjointPartition i).property.continuous.comp_continuousOn
      ((A.param (D.index i)).continuousOn.mono (closedBall_subset_simonAngularSource D i))
    exact ((hρ.mul hR).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

end
end Schauder.Analyticity
