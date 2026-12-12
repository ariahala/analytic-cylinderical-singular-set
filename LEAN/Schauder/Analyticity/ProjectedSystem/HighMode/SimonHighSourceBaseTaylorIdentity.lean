import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentPhysical
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentProjectedEstimate
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactCellPartitionIntegral
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiWeakDerivative

/-! # The physical base-current Taylor remainder for the high source -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {K : Set (Point n)}

private theorem hasDerivAt_covector_smulRay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] ℝ) (z w : X) (hJ : DifferentiableAt ℝ J 0) :
    HasDerivAt (fun t : ℝ => J (t • z) w) ((fderiv ℝ J 0 z) w) 0 := by
  let L : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have h := L.hasFDerivAt.comp (0 : X) hJ.hasFDerivAt
  have hline := hasDerivAt_areaJet_ray h.differentiableAt z
  rw [h.fderiv] at hline
  simpa only [L, Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    zero_add] using hline

private theorem covector_smulRay_remainder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] ℝ) (z w : X) (r μ : ℝ) (F : ℝ → ℝ)
    (hF : F = fun t => (r * μ) * J (t • z) w) (hJ : DifferentiableAt ℝ J 0) :
    F 1 - F 0 - deriv F 0 = r * (μ * (J z - J 0 - fderiv ℝ J 0 z) w) := by
  rw [hF, ((hasDerivAt_covector_smulRay J z w hJ).const_mul (r * μ)).deriv]
  simp only [one_smul, zero_smul, sub_apply]
  ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 2000 in
/-- The derivative in amplitude of the physical base-height coefficient is
the Hessian of the covariant density in its isolated base-gradient slot. -/
theorem hasDerivAt_simonPhysicalAmplitudeChartCoefficient_height_succ
    (A : LinkAtlas l Γ) (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ, Vec d)) (j : Fin (n + 1)) (i : Fin A.count) (p : Point n) (x : Vec l)
    (hJ : DifferentiableAt ℝ (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)) 0) :
    let F (t : ℝ) := simonPhysicalAmplitudeChartCoefficient A v hk (t • a) (t • b) (t • H)
      0 0 η j.succ i p x
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    let z := simonTranslationCovariantTrialJet A a b H p i x
    let slot := simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight (η (A.param i x)))
    HasDerivAt F (p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) x).det * (fderiv ℝ J 0 z) slot) 0 := by
  intro F J z slot
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  have hz (t : ℝ) : simonTranslationCovariantTrialJet A (t • a) (t • b) (t • H) p i x = t • z := by
    simp only [simonTranslationCovariantTrialJet, simonPhysicalFieldJet_smul, map_smul, z]
  have he : F = fun t => (p.1 ^ (k - 1) * μ) * J (t • z) slot := by
    funext t
    change simonPhysicalAmplitudeChartCoefficient A v hk (t • a) (t • b) (t • H) 0 0 η j.succ i p x = _
    rw [simonPhysicalAmplitudeChartCoefficient_height_succ_eq]
    simp only [simonCovariantHeightBaseCurrent, hz]
    exact (mul_assoc _ _ _).symm
  rw [he]
  exact (hasDerivAt_covector_smulRay J z slot hJ).const_mul _

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 3500 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the model amplitude and its derivative from the physical
base column gives the chart Taylor remainder with the original polar weight. -/
theorem simonPhysicalAmplitudeChartCoefficient_height_succ_taylorRemainder
    (A : LinkAtlas l Γ) (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ, Vec d)) (j : Fin (n + 1)) (i : Fin A.count) (p : Point n) (x : Vec l)
    (hJ : DifferentiableAt ℝ (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)) 0) :
    let F (t : ℝ) := simonPhysicalAmplitudeChartCoefficient A v hk (t • a) (t • b) (t • H)
      0 0 η j.succ i p x
    F 1 - F 0 - deriv F 0 = p.1 ^ (k - 1) *
      simonHighBaseCurrentRemainder v hk j i x (simonTranslationCovariantTrialJet A a b H p i x) (η (A.param i x)) := by
  intro F
  let X := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  let J : X → X →L[ℝ] ℝ := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  let z : X := simonTranslationCovariantTrialJet A a b H p i x
  let slot : X :=
    simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight (η (A.param i x)))
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  have hz (t : ℝ) : simonTranslationCovariantTrialJet A (t • a) (t • b) (t • H) p i x = t • z := by
    simp only [simonTranslationCovariantTrialJet, simonPhysicalFieldJet_smul, map_smul, z]
  have hF : F = fun t => (p.1 ^ (k - 1) * μ) * J (t • z) slot := by
    funext t
    change simonPhysicalAmplitudeChartCoefficient A v hk (t • a) (t • b) (t • H) 0 0 η j.succ i p x = _
    rw [simonPhysicalAmplitudeChartCoefficient_height_succ_eq]
    simp only [simonCovariantHeightBaseCurrent, hz]
    exact (mul_assoc _ _ _).symm
  unfold simonHighBaseCurrentRemainder
  exact covector_smulRay_remainder (X := X) J z slot (p.1 ^ (k - 1)) μ F hF hJ

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem HasSimonGaugeModelGeometry.differentiableAt_covariantCovector_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    DifferentiableAt ℝ (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)) 0 := by
  obtain ⟨_, _, _, _, hDir, hTr, _⟩ := hg
  let X := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  have h := contDiffAt_simonCovariantAreaFirstJetDensity (n := n) hs hU h₀ v hv hk i (hDir i) (hTr i) hx
  have hpart : ContDiffAt ℝ ∞ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x) (0 : X) :=
    h.comp (0 : X) (f := fun z : X => (x,z)) (contDiffAt_const.prodMk contDiffAt_id)
  exact (hpart.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

open private contDiffAt_integral_compactCell
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity
open private timeDerivative_contDiffAt
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiWeakDerivative
open private hasDerivAt_spaceSlice_fderiv
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

set_option maxHeartbeats 850000 in
private theorem hasFDerivAt_integral_precompactCell {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : AnnularChartCover A)
    (i : Fin D.count) (F : E → Vec l → ℝ) (q : E)
    (hF : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ 1 F.uncurry (q,x)) :
    let C := simonPrecompactAngularCell D i
    let G (x : Vec l) := fderiv ℝ (fun p => F p x) q
    HasFDerivAt (fun p => ∫ x in C, F p x) (∫ x in C, G x) q ∧ IntegrableOn G C := by
  intro C G
  let B := closedBall (D.center i) (D.radius i)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hCB : C ⊆ B := simonPrecompactAngularCell_subset_closedBall D i
  have hn : ∀ᶠ p in 𝓝 q, ∀ x ∈ B, ContDiffAt ℝ 1 F.uncurry (p,x) :=
    hB.eventually_forall_of_forall_eventually fun x hx => (hF x hx).eventually (by simp)
  obtain ⟨O, ⟨hq, hO⟩, hsub⟩ := (nhds_basis_opens q).mem_iff.mp hn
  refine ⟨hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := F)
    (hO.mem_nhds hq) hB ((measure_mono hCB).trans_lt hB.measure_lt_top).ne hCB
    (fun z hz => (hsub hz.1 z.2 hz.2).contDiffWithinAt), ?_⟩
  let L : ((E × Vec l) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × Vec l) ℝ).flip (ContinuousLinearMap.inl ℝ E (Vec l))
  have hg : ContinuousOn G B := by
    have hc : ContinuousOn (fun x => L (fderiv ℝ F.uncurry (q,x))) B := by
      intro x hx
      exact (L.continuous.continuousAt.comp (((hF x hx).continuousAt_fderiv (by simp)).comp
        (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
    refine hc.congr fun x hx => ?_
    have hs : HasFDerivAt (fun p : E => (p,x)) (ContinuousLinearMap.inl ℝ E (Vec l)) q :=
      hasFDerivAt_prodMk_left q x
    exact (((hF x hx).differentiableAt (by simp)).hasFDerivAt.comp q hs).fderiv
  exact (hg.integrableOn_compact hB).mono_set hCB

set_option maxHeartbeats 1400000 in
private theorem dirDeriv_integral_precompactCell {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : AnnularChartCover A)
    (i : Fin D.count) (F : E → Vec l → ℝ) (q e : E)
    (hF : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ 1 F.uncurry (q,x)) :
    let C := simonPrecompactAngularCell D i
    let G (x : Vec l) := (fderiv ℝ (fun p => F p x) q) e
    DifferentiableAt ℝ (fun p => ∫ x in C, F p x) q ∧
      IntegrableOn G C ∧
      (fderiv ℝ (fun p => ∫ x in C, F p x) q) e = ∫ x in C, G x := by
  intro C G
  obtain ⟨h, hi⟩ := hasFDerivAt_integral_precompactCell D i F q hF
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  refine ⟨h.differentiableAt, L.integrable_comp hi, ?_⟩
  rw [h.fderiv]
  exact L.integral_comp_comm hi |>.symm

set_option maxHeartbeats 1800000 in
private theorem hasDerivAt_integral_precompactCell (D : AnnularChartCover A)
    (i : Fin D.count) (F : ℝ → Vec l → ℝ) (t : ℝ)
    (hF : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ 1 F.uncurry (t,x)) :
    HasDerivAt (fun a => ∫ x in simonPrecompactAngularCell D i, F a x)
      (∫ x in simonPrecompactAngularCell D i, deriv (fun a => F a x) t) t := by
  obtain ⟨hd, _, he⟩ := dirDeriv_integral_precompactCell D i F t 1 hF
  exact hd.hasDerivAt.congr_deriv he

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxRecDepth 1500 in
set_option cleanup.letToHave false in
/-- The amplitude Taylor remainder of an integrated base divergence is the
sum of the cell integrals of the base derivatives of its Taylor currents. -/
theorem AnnularChartCover.integratedBaseDivergence_taylorRemainder
    (D : AnnularChartCover A) (f : Fin (n + 1) → Fin D.count → ℝ → Point n → Vec l → ℝ) (p : Point n)
    (h₀ : ∀ j i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ ∞ (fun z : ℝ × Point n × Vec l => f j i z.1 z.2.1 z.2.2) (0,p,x))
    (h₁ : ∀ j i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ 1 (fun z : Point n × Vec l => f j i 1 z.1 z.2) (p,x)) :
    let F (j : Fin (n + 1)) (t : ℝ) (q : Point n) := ∑ i, ∫ x in simonPrecompactAngularCell D i, f j i t q x
    let B (t : ℝ) := ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (F j t) p
    B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      ∑ j : Fin (n + 1), dirDeriv (coordDir n j)
        (fun q => f j i 1 q x - f j i 0 q x - deriv (fun t => f j i t q x) 0) p := by
  intro F B
  let C := simonPrecompactAngularCell D
  let J (j : Fin (n+1)) (i : Fin D.count) (q : Point n) (x : Vec l) := deriv (fun t => f j i t q x) 0
  let M (j : Fin (n+1)) (q : Point n) := ∑ i, ∫ x in C i, J j i q x
  have h0cell (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ 1 (f j i 0).uncurry (p,x) :=
    (((h₀ j i x hx).comp (p,x) (f := fun z : Point n × Vec l => ((0 : ℝ),z))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
  have hJcell (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ 1 (J j i).uncurry (p,x) := timeDerivative_contDiffAt ((h₀ j i x hx).of_le (by simp))
  have hJoint (j : Fin (n + 1)) : ContDiffAt ℝ 2 (F j).uncurry (0,p) := by
    refine (ContDiffAt.sum fun i _ => contDiffAt_integral_compactCell D i
      (fun z : (ℝ × Point n) × Vec l => f j i z.1.1 z.1.2 z.2) (0,p) (fun x hx => ?_)).of_le (by simp)
    exact (h₀ j i x hx).comp ((0,p),x)
      (f := fun z : (ℝ × Point n) × Vec l => (z.1.1,z.1.2,z.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have hAmp (j : Fin (n + 1)) : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => F j t q) (M j q) 0 := by
    have hn (i : Fin D.count) : ∀ᶠ q in 𝓝 p, ∀ x ∈ closedBall (D.center i) (D.radius i),
        ContDiffAt ℝ 1 (fun z : ℝ × Point n × Vec l => f j i z.1 z.2.1 z.2.2) (0,q,x) := by
      apply (isCompact_closedBall (D.center i) (D.radius i)).eventually_forall_of_forall_eventually
      intro x hx
      have hinc : ContinuousAt (fun z : Point n × Vec l => ((0 : ℝ),z)) (p,x) :=
        continuousAt_const.prodMk continuousAt_id
      exact hinc.tendsto (((h₀ j i x hx).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [eventually_all.mpr hn] with q hq
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_integral_precompactCell D i
      (fun t x => f j i t q x) 0 (fun x hx => (hq i x hx).comp (0,x)
        (f := fun z : ℝ × Vec l => (z.1,q,z.2))
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))
  have hB : HasDerivAt B (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (M j) p) 0 :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_spaceSlice_fderiv (hJoint j) (hAmp j) (coordDir n j)
  have hOuter (j : Fin (n + 1)) (g : Fin D.count → Point n → Vec l → ℝ)
      (hg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ContDiffAt ℝ 1 (g i).uncurry (p,x)) :
      dirDeriv (coordDir n j) (fun q => ∑ i, ∫ x in C i, g i q x) p =
        ∑ i, ∫ x in C i, dirDeriv (coordDir n j) (fun q => g i q x) p := by
    have hi (i : Fin D.count) := dirDeriv_integral_precompactCell D i (g i) p (coordDir n j) (hg i)
    rw [dirDeriv, fderiv_fun_sum (fun i _ => (hi i).1), sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hi i).2.2
  have h1 (j : Fin (n + 1)) := hOuter j (fun i => f j i 1) (h₁ j)
  have h0 (j : Fin (n + 1)) := hOuter j (fun i => f j i 0) (h0cell j)
  have hJ (j : Fin (n + 1)) := hOuter j (J j) (hJcell j)
  have hB1 : B 1 = ∑ j : Fin (n + 1), ∑ i, ∫ x in C i, dirDeriv (coordDir n j) (fun q => f j i 1 q x) p :=
    Finset.sum_congr rfl fun j _ => h1 j
  have hB0 : B 0 = ∑ j : Fin (n + 1), ∑ i, ∫ x in C i, dirDeriv (coordDir n j) (fun q => f j i 0 q x) p :=
    Finset.sum_congr rfl fun j _ => h0 j
  have hBJ : (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (M j) p) =
      ∑ j : Fin (n + 1), ∑ i, ∫ x in C i, dirDeriv (coordDir n j) (fun q => J j i q x) p :=
    Finset.sum_congr rfl fun j _ => hJ j
  have hswap (g : Fin (n + 1) → Fin D.count → ℝ) :
      (∑ j, ∑ i, g j i) = ∑ i, ∑ j, g j i := Finset.sum_comm
  rw [hB.deriv, hB1, hB0, hBJ, hswap, hswap, hswap,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hh (j : Fin (n + 1)) (g : Point n → Vec l → ℝ)
      (hg : ∀ x, x ∈ closedBall (D.center i) (D.radius i) → ContDiffAt ℝ 1 g.uncurry (p,x)) :
      IntegrableOn (fun x => dirDeriv (coordDir n j) (fun q => g q x) p) (C i) :=
    (dirDeriv_integral_precompactCell D i g p (coordDir n j) hg).2.1
  let R (j : Fin (n + 1)) (x : Vec l) := dirDeriv (coordDir n j)
    (fun q => f j i 1 q x - f j i 0 q x - J j i q x) p
  have hrow (j : Fin (n + 1)) :
      (∫ x in C i, dirDeriv (coordDir n j) (fun q => f j i 1 q x) p) -
      (∫ x in C i, dirDeriv (coordDir n j) (fun q => f j i 0 q x) p) -
      (∫ x in C i, dirDeriv (coordDir n j) (fun q => J j i q x) p) = ∫ x in C i, R j x := by
    have h1i := hh j (f j i 1) (h₁ j i)
    have h0i := hh j (f j i 0) (h0cell j i)
    have hJi := hh j (J j i) (hJcell j i)
    let P (x : Vec l) := dirDeriv (coordDir n j) (fun q => f j i 1 q x) p -
      dirDeriv (coordDir n j) (fun q => f j i 0 q x) p
    have hPi : IntegrableOn P (C i) := h1i.sub h0i
    rw [← integral_sub h1i h0i]
    change (∫ x in C i, P x) - (∫ x in C i, dirDeriv (coordDir n j) (fun q => J j i q x) p) = _
    rw [← integral_sub hPi hJi]
    refine setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) fun x hx => ?_
    have hx' := simonPrecompactAngularCell_subset_closedBall D i hx
    have hDiff (g : Point n → Vec l → ℝ) (hg : ContDiffAt ℝ 1 g.uncurry (p,x)) :
        DifferentiableAt ℝ (fun q => g q x) p :=
      (hg.comp p (f := fun q : Point n => (q,x)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h1' := hDiff _ (h₁ j i x hx')
    have h0' := hDiff _ (h0cell j i x hx')
    have hJ' := hDiff _ (hJcell j i x hx')
    change P x - (fderiv ℝ (fun q => J j i q x) p) (coordDir n j) =
      (fderiv ℝ (((fun q => f j i 1 q x) - fun q => f j i 0 q x) - fun q => J j i q x) p) (coordDir n j)
    rw [((h1'.hasFDerivAt.sub h0'.hasFDerivAt).sub hJ'.hasFDerivAt).fderiv]
    rfl
  simp_rw [hrow]
  rw [← integral_finsetSum _ (fun j _ => hh j
    (fun q x => f j i 1 q x - f j i 0 q x - J j i q x)
    (fun x hx => ((h₁ j i x hx).sub (h0cell j i x hx)).sub (hJcell j i x hx)))]

open private contDiffAt_amplitudeJet from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity
open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 175000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 3000 in
set_option cleanup.letToHave false in
/-- The amplitude Taylor remainder of the normalized physical base part
of the high equation equals the integrated weighted Taylor current on
the disjoint chart cells. The resulting tested remainder is continuous on
every closed core. -/
theorem HasSimonGaugeModelGeometry.highEulerBaseDivergence_taylorRemainder_cells_continuousOn
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A) (p : Point n) (hp : 0 < p.1)
    (hlabel : u.label p ∈ U)
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A u.translation u.label u.field p (D.index i) x)) :
    let B (t : ℝ) := (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
      (t • u.translation) (t • u.label) (t • u.field) 0 0 (simonJacobiFixedField A η) j.succ) p) / p.1 ^ (k - 2)
    (B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p (D.index i) x
        ((η.val (A.param (D.index i) x)).val)) ∧ ∀ i, ContinuousOn
      (fun x => simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p (D.index i) x
        ((η.val (A.param (D.index i) x)).val)) (closedBall (D.center i) (D.radius i)) := by
  intro B
  let ηC := simonJacobiFixedField A η
  let f (j : Fin (n + 1)) (i : Fin D.count) (t : ℝ) (q : Point n) (x : Vec l) :=
    simonPhysicalAmplitudeChartCoefficient A v hk (t • u.translation) (t • u.label) (t • u.field)
      0 0 ηC j.succ (D.index i) q x
  let R (j : Fin (n + 1)) (i : Fin D.count) (q : Point n) (x : Vec l) :=
    f j i 1 q x - f j i 0 q x - deriv (fun t => f j i t q x) 0
  have hη : ∀ i, ContDiffOn ℝ ∞ (fun x => ηC (A.param i x)) (A.param i).source :=
    fun i => contDiffOn_infty.mpr (η.property i)
  have hf₀ (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Point n × Vec l => f j i z.1 z.2.1 z.2.2) (0,p,x) :=
    hg.contDiffAt_simonPhysicalAmplitudeChartCoefficient hU h₀ hv hk u 0 0 ηC hη j.succ p (D.index i)
      hp (closedBall_subset_simonAngularSource D i hx)
  have hf₁ (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ 1 (f j i 1).uncurry (p,x) := by
    let a := D.index i
    have hsrc := closedBall_subset_simonAngularSource D i hx
    have hηslot := contDiffAt_amplitudeJet (A := A) (n := n) (0 : Vec d) (0 : linkDegreeOneSubspace A k)
      ηC hη j.succ p a hp hsrc
    have hH := (u.smoothHeight a).contDiffAt
      ((isOpen_univ.prod (A.param a).open_source).mem_nhds
        (show (p,x) ∈ univ ×ˢ (A.param a).source from ⟨mem_univ _, hsrc⟩))
    have hQ := hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk u.translation u.label u.field p a hp hsrc
      hlabel u.smoothTranslation.contDiffAt u.smoothLabel.contDiffAt hH (hReg i x hx)
    have hr : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => z.1.1) (p,x) := contDiffAt_fst.fst
    have hμ := (((contDiffOn_chartDensity A a).contDiffAt ((A.param a).open_source.mem_nhds hsrc)).comp
      (p,x) (f := Prod.snd) contDiffAt_snd)
    change ContDiffAt ℝ 1 (fun z : Point n × Vec l => f j i 1 z.1 z.2) (p,x)
    simp only [f, one_smul, simonPhysicalAmplitudeChartCoefficient]
    exact (((hr.pow (k - 1)).mul hμ).mul (hQ.clm_apply hηslot)).of_le (by simp)
  have hR (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ 1 (R j i).uncurry (p,x) := by
    have hz := ((hf₀ j i x hx).comp (p,x) (f := fun z : Point n × Vec l => ((0 : ℝ),z))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact ((hf₁ j i x hx).sub hz).sub (timeDerivative_contDiffAt ((hf₀ j i x hx).of_le (by simp)))
  have hPoint (i : Fin D.count) (x : Vec l) (hx' : x ∈ closedBall (D.center i) (D.radius i)) :
      (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (fun q => R j i q x) p) / p.1 ^ (k - 2) =
        simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p (D.index i) x
          ((η.val (A.param (D.index i) x)).val) := by
    have hJ := hg.differentiableAt_covariantCovector_zero hU h₀ hv hk (D.index i)
      (closedBall_subset_simonAngularSource D i hx')
    let w : Vec d := (η.val (A.param (D.index i) x)).val
    let M (j : Fin (n + 1)) (q : Point n) := simonHighBaseCurrentRemainder v hk j (D.index i) x
      (simonTranslationCovariantTrialJet A u.translation u.label u.field q (D.index i) x) w
    have he (j : Fin (n + 1)) (q : Point n) : R j i q x = q.1 ^ (k - 1) * M j q :=
      simonPhysicalAmplitudeChartCoefficient_height_succ_taylorRemainder A v hk u.translation u.label u.field
        ηC j (D.index i) q x hJ
    have hM (j : Fin (n + 1)) : DifferentiableAt ℝ (M j) p := by
      have hd : DifferentiableAt ℝ (fun q : Point n => R j i q x) p :=
        ((hR j i x hx').comp p (f := fun q : Point n => (q,x))
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have hr : DifferentiableAt ℝ (fun q : Point n => q.1 ^ (k - 1)) p := differentiableAt_fst.pow _
      have hi : DifferentiableAt ℝ (fun q : Point n => (q.1 ^ (k - 1))⁻¹) p := hr.inv (pow_ne_zero _ hp.ne')
      have hmul : DifferentiableAt ℝ (fun q : Point n => R j i q x * (q.1 ^ (k - 1))⁻¹) p := hd.mul hi
      refine hmul.congr_of_eventuallyEq ?_
      have hp' : p.1 ∈ Ioi (0 : ℝ) := hp
      filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp')] with q hq
      change 0 < q.1 at hq
      rw [← div_eq_mul_inv, he, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hq.ne')]
    have heFun (j : Fin (n + 1)) : (fun q => R j i q x) = fun q => q.1 ^ (k - 1) * M j q := funext (he j)
    have hrow : p.1 * (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (fun q => R j i q x) p) =
        p.1 ^ (k - 1) * simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p (D.index i) x w := by
      calc
        _ = p.1 * (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (fun q => q.1 ^ (k - 1) * M j q) p) :=
          congrArg (p.1 * ·) (Finset.sum_congr rfl fun j _ =>
            congrArg (fun Q : Point n → ℝ => dirDeriv (coordDir n j) Q p) (heFun j))
        _ = _ := radial_mul_highBaseDivergenceRemainder (v := v) hk u.translation u.label u.field
          p (D.index i) x w hM
    apply (div_eq_iff (pow_ne_zero _ hp.ne')).mpr
    apply mul_left_cancel₀ hp.ne'
    have hscale : p.1 ^ (k - 1) = p.1 * p.1 ^ (k - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [mul_left_comm p.1, ← hscale, mul_comm _ (p.1 ^ (k - 1))]
    exact hrow
  constructor
  · have hTaylor := D.integratedBaseDivergence_taylorRemainder f p hf₀ hf₁
    let B₀ (t : ℝ) := ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
      (t • u.translation) (t • u.label) (t • u.field) 0 0 ηC j.succ) p
    change B₀ 1 - B₀ 0 - deriv B₀ 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (fun q => R j i q x) p at hTaylor
    change B₀ 1 / p.1 ^ (k - 2) - B₀ 0 / p.1 ^ (k - 2) -
      deriv (fun t => B₀ t / p.1 ^ (k - 2)) 0 = _
    rw [deriv_div_const, ← sub_div, ← sub_div, hTaylor, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) fun x hx => ?_
    rw [← div_eq_mul_inv]
    exact hPoint i x (simonPrecompactAngularCell_subset_closedBall D i hx)
  · intro i
    have hcont (j : Fin (n + 1)) : ContinuousOn
        (fun x => dirDeriv (coordDir n j) (fun q => R j i q x) p) (closedBall (D.center i) (D.radius i)) := by
      let E (x : Vec l) := (fderiv ℝ (R j i).uncurry (p,x)) (coordDir n j,0)
      have hE : ContinuousOn E (closedBall (D.center i) (D.radius i)) := by
        intro x hx
        have he : ContinuousAt (fun y : Vec l => (p,y)) x := continuousAt_const.prodMk continuousAt_id
        exact ((((hR j i x hx).continuousAt_fderiv (by simp)).comp he).clm_apply
          continuousAt_const).continuousWithinAt
      refine hE.congr fun x hx => ?_
      have hd : HasFDerivAt (fun q : Point n => (q,x)) (ContinuousLinearMap.inl ℝ (Point n) (Vec l)) p :=
        hasFDerivAt_prodMk_left p x
      exact congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j))
        (((hR j i x hx).differentiableAt (by simp)).hasFDerivAt.comp p hd).fderiv
    exact ((continuousOn_finsetSum _ (fun j _ => hcont j)).div_const _).congr
      (fun x hx => (hPoint i x hx).symm)

/-- The amplitude Taylor remainder of the normalized physical base part
of the high equation equals the integrated weighted Taylor current on
the disjoint chart cells. It needs no stationarity. -/
theorem HasSimonGaugeModelGeometry.highEulerBaseDivergence_taylorRemainder_eq_sum_cells
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A) (p : Point n) (hp : 0 < p.1)
    (hlabel : u.label p ∈ U)
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A u.translation u.label u.field p (D.index i) x)) :
    let B (t : ℝ) := (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
      (t • u.translation) (t • u.label) (t • u.field) 0 0 (simonJacobiFixedField A η) j.succ) p) / p.1 ^ (k - 2)
    B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      simonHighBaseDivergenceRemainder v hk u.translation u.label u.field p (D.index i) x
        ((η.val (A.param (D.index i) x)).val) :=
  (hg.highEulerBaseDivergence_taylorRemainder_cells_continuousOn hU h₀ hv hk hk₂ D u η p hp hlabel hReg).1

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The same base Taylor identity in the smooth partition used by the high
Sobolev assembly, provided the volume-normalized tested remainder is
compatible on chart overlaps. -/
theorem HasSimonGaugeModelGeometry.highEulerBaseDivergence_taylorRemainder_eq_partition
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A) (p : Point n) (hp : 0 < p.1)
    (hlabel : u.label p ∈ U)
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A u.translation u.label u.field p (D.index i) x)) :
    letI := A.chartedSpace
    let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
    let R (i : Fin D.count) (x : Vec l) := simonHighBaseDivergenceRemainder v hk u.translation u.label u.field
      p (D.index i) x ((η.val (A.param (D.index i) x)).val)
    let g (i : Fin D.count) (x : Vec l) := R i x / μ i x
    let B (t : ℝ) := (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
      (t • u.translation) (t • u.label) (t • u.field) 0 0 (simonJacobiFixedField A η) j.succ) p) / p.1 ^ (k - 2)
    (∀ i j x y, x ∈ closedBall (D.center i) (D.radius i) → y ∈ closedBall (D.center j) (D.radius j) →
      A.param (D.index i) x = A.param (D.index j) y → g i x = g j y) →
    B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in ball (D.center i) (D.radius i),
      D.angularAdjointPartition i (A.param (D.index i) x) * R i x := by
  let _ := A.chartedSpace
  intro μ R g B hcompat
  obtain ⟨hCell, hR⟩ := hg.highEulerBaseDivergence_taylorRemainder_cells_continuousOn hU h₀ hv hk hk₂ D u η p hp hlabel hReg
  have hpos (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) : 0 < μ i x :=
    Real.sqrt_pos.mpr (A.posDef_chartMetric (closedBall_subset_simonAngularSource D i hx)).det_pos
  have hcont (i : Fin D.count) : ContinuousOn (g i) (closedBall (D.center i) (D.radius i)) :=
    (hR i).div ((A.continuousOn_chartDensity (D.index i)).mono (closedBall_subset_simonAngularSource D i))
      (fun x hx => (hpos i x hx).ne')
  have hμ (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) : μ i x * g i x = R i x := by
    change μ i x * (R i x / μ i x) = R i x
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hpos i x hx).ne']
  calc
    B 1 - B 0 - deriv B 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i, R i x := hCell
    _ = ∑ i, ∫ x in simonPrecompactAngularCell D i, μ i x * g i x := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) ?_
      exact fun x hx => (hμ i x (simonPrecompactAngularCell_subset_closedBall D i hx)).symm
    _ = ∑ i, ∫ x in ball (D.center i) (D.radius i), μ i x *
        (D.angularAdjointPartition i (A.param (D.index i) x) * g i x) :=
      D.sum_integral_precompactAngularCell_eq_partition g hcont hcompat
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun measurableSet_ball ?_
      intro x hx
      change μ i x * (D.angularAdjointPartition i (A.param (D.index i) x) * g i x) =
        D.angularAdjointPartition i (A.param (D.index i) x) * R i x
      rw [mul_left_comm, hμ i x (ball_subset_closedBall hx)]

end
end Schauder.Analyticity
