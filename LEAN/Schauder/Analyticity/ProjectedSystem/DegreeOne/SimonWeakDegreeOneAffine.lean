import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighApproximation
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneSourceCylinder
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity

/-! # The constant and linear degree-one terms on weak mixed triples -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped InnerProductSpace Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {R : ℝ}

open private WeakTranslationFields weakTranslationFields weakTranslationInputCLM
  weakTranslationDivergenceInput_eq_clm from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private simonTranslationCovariantTrialJet_smul from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 1500
set_option cleanup.letToHave false

private theorem scaled_degreeOneOp_eq_weightedBlocks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point n → E)
    {p : Point n} (hp : 0 < p.1) :
    p.1^2 • degreeOneOp k f p = rSqCylHessian f p 0 0 +
      ((k : ℝ) + 1) • rCylGradient f p 0 + ∑ j : Fin n, rSqCylHessian f p j.succ j.succ := by
  have hscale : p.1 * p.1 * (((k : ℝ) + 1) / p.1) = ((k : ℝ) + 1) * p.1 := by
    field_simp [hp.ne']
  simp only [degreeOneOp, rSqCylHessian, rCylGradient, PiLp.smul_apply, weightedHessian,
    cylGradient, coordDir, Fin.cases_zero, Fin.cases_succ,
    smul_add, Finset.smul_sum, smul_smul, pow_two, hscale]

set_option maxHeartbeats 2300000 in
private theorem exists_degreeOneAffine_approximants
    (T : SimonWeakTranslationTrial A k n (s+3) R) (D : AnnularChartCover A)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    {p : Point n} (hp : p ∈ cylinder n R) :
    ∃ S : ℕ → SimonTranslationTrial A hs k n R,
      Tendsto (fun j => ((S j).jetInput D e hm p, (S j).baseInput D e hm p)) atTop
        (𝓝 (D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p)) ∧
      Tendsto (fun j => p.1^2 • degreeOneOp k (S j).label p) atTop
        (𝓝 (p.1^2 • degreeOneOp k T.label p)) := by
  obtain ⟨S, hS, _⟩ := T.exists_tendsto_smooth_high_data (hs := hs) hp
  refine ⟨S, ?_, ?_⟩
  · let J := weakTranslationInputCLM D hs e hm
    have hlim := J.continuous.continuousAt.tendsto.comp hS
    rw [← weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hp T.contDiffOn_divided] at hlim
    refine hlim.congr' (Eventually.of_forall fun j => ?_)
    exact (weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hp
      (((S j).smooth_divided_sobolevHeight _).of_le (by simp))).symm.trans
        ((S j).weakTranslationDivergenceInput_eq D e hm hp)
  · let X := WeakTranslationFields A k n s
    let E := ↥(linkDegreeOneSubspace A k)
    let g (x : X) := x.1.2.2
    let H (x : X) := x.2.1.2.1
    let G (x : X) : E := H x 0 0 + ((k : ℝ) + 1) • g x 0 + ∑ j : Fin n, H x j.succ j.succ
    have hg : Continuous g := continuous_snd.comp (continuous_snd.comp continuous_fst)
    have hH : Continuous H := continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hHi (i : Fin (n+1)) : Continuous (fun x : X => H x i i) :=
      (PiLp.continuous_apply 2 _ i).comp ((PiLp.continuous_apply 2 _ i).comp hH)
    have hg₀ : Continuous (fun x : X => g x 0) := (PiLp.continuous_apply 2 _ 0).comp hg
    have hrad : Continuous (fun x : X => ((k : ℝ) + 1) • g x 0) :=
      (continuous_const (y := ((k : ℝ) + 1))).smul hg₀
    have htan : Continuous (fun x : X => ∑ j : Fin n, H x j.succ j.succ) :=
      continuous_finsetSum _ fun j _ => hHi j.succ
    have hG : Continuous G := ((hHi 0).add hrad).add htan
    have hvalue (w : Point n → LinkSobolev A (s+3)) (a : Point n → Vec d) (b : Point n → E) :
        G (weakTranslationFields w a b p) = p.1^2 • degreeOneOp k b p :=
      (scaled_degreeOneOp_eq_weightedBlocks (k := k) b hp.1.1).symm
    have hlim := hG.continuousAt.tendsto.comp hS
    rw [hvalue] at hlim
    exact hlim.congr' (Eventually.of_forall fun j => hvalue _ _ _)

private theorem degreeOneOp_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b b' : Point n → E} {p : Point n} (hb : b =ᶠ[𝓝 p] b') :
    degreeOneOp k b p = degreeOneOp k b' p := by
  have h₁ (u : Point n) : dirDeriv u b =ᶠ[𝓝 p] dirDeriv u b' :=
    hb.fderiv.mono fun _ he => congrArg (fun L : Point n →L[ℝ] E => L u) he
  have h₂ (u : Point n) : dirDeriv u (dirDeriv u b) p = dirDeriv u (dirDeriv u b') p :=
    congrArg (fun L : Point n →L[ℝ] E => L u) (h₁ u).fderiv_eq
  simp only [degreeOneOp, h₂, (h₁ (radialDir n)).eq_of_nhds]

omit [CompactSpace Γ] in
private theorem degreeOnePhysicalBalance_congr_germ (D : AnnularChartCover A) (hk : k = l + 1)
    {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
    {H H' : Point n → C(Γ, Vec d)} {p : Point n}
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (u : linkDegreeOneSubspace A k) :
    simonPhysicalTestedBalance A D v hk a b H 0 u 0 p =
      simonPhysicalTestedBalance A D v hk a' b' H' 0 u 0 p := by
  have hCoeff (c : Fin ((n+1)+1)) :
      simonPhysicalAmplitudeCoefficient A D v hk a b H 0 u 0 c =ᶠ[𝓝 p]
        simonPhysicalAmplitudeCoefficient A D v hk a' b' H' 0 u 0 c := by
    filter_upwards [ha.eventually_nhds, hb.eventually_nhds, hH.eventually_nhds] with q haq hbq hHq
    change a =ᶠ[𝓝 q] a' at haq
    change b =ᶠ[𝓝 q] b' at hbq
    change H =ᶠ[𝓝 q] H' at hHq
    have hjet (i : Fin A.count) (x : Vec l) :
        simonPhysicalFieldJet A a b H q i x = simonPhysicalFieldJet A a' b' H' q i x := by
      have he : (fun y => H y (A.param i x)) =ᶠ[𝓝 q] fun y => H' y (A.param i x) :=
        hHq.mono fun y hy => congrArg (fun f : C(Γ, Vec d) => f (A.param i x)) hy
      simp only [simonPhysicalFieldJet, haq.fderiv_eq, hbq.fderiv_eq, hbq.eq_of_nhds,
        hHq.eq_of_nhds, he.fderiv_eq]
    simp only [simonPhysicalAmplitudeCoefficient, simonPhysicalAmplitudeChartCoefficient, hjet]
  simp only [simonPhysicalTestedBalance, dirDeriv, (hCoeff _).fderiv_eq, (hCoeff 0).eq_of_nhds]

private theorem degreeOneAffine_amplitude_small {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {δ : ℝ} (hδ : 0 < δ) (x : X) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < δ := by
  simp only [norm_smul]
  have hopen : IsOpen {t : ℝ | ‖t‖ * ‖x‖ < δ} :=
    isOpen_lt (continuous_id.norm.mul continuous_const) continuous_const
  refine hopen.mem_nhds ?_
  change ‖(0 : ℝ)‖ * ‖x‖ < δ
  simpa only [norm_zero, zero_mul] using hδ

private theorem degreeOneAffine_dirDeriv_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Point n → X} {p : Point n}
    (hf : DifferentiableAt ℝ f p) (t : ℝ) (u : Point n) :
    dirDeriv u (t • f) p = t • dirDeriv u f p := by
  exact congrArg (fun L : Point n →L[ℝ] X => L u) (hf.hasFDerivAt.const_smul t).fderiv

private theorem degreeOneAffine_zero_derivative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ℝ → ℝ} {Q : X → ℝ}
    (hQ : DifferentiableAt ℝ Q 0) (z : X)
    (hF : F =ᶠ[𝓝 (0 : ℝ)] fun t => Q (t • z)) (hF0 : F 0 = 0) :
    Q 0 = 0 ∧ HasDerivAt F (fderiv ℝ Q 0 z) 0 := by
  have hzero : F 0 = Q ((0 : ℝ) • z) := hF.eq_of_nhds
  rw [zero_smul, hF0] at hzero
  have hder : HasDerivAt (fun t : ℝ => Q (t • z)) (fderiv ℝ Q 0 z) 0 := by
    simpa only [HasLineDerivAt, zero_add] using hQ.hasFDerivAt.hasLineDerivAt z
  exact ⟨hzero.symm, hder.congr_of_eventuallyEq hF⟩

section Affine

private abbrev DegreeOneChartInput (D : AnnularChartCover A) (b₀ n s : ℕ) :=
  SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)

variable {D : AnnularChartCover A}

variable (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
  (chart : NormalizedLinkChart A k) (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
  (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
  (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
  (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
  (u : linkDegreeOneSubspace A k) (Q : DegreeOneChartInput D b₀ n s × (Fin (n+1) → DegreeOneChartInput D b₀ n s) → ℝ)
  (hQ : DifferentiableAt ℝ Q 0) {δ : ℝ} (hδ : 0 < δ)
  (hPhysical : ∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (z : Point n → DegreeOneChartInput D b₀ n s) (p : Point n) (dz : Fin (n+1) → DegreeOneChartInput D b₀ n s),
    0 < p.1 → ‖z p‖ < δ → DifferentiableAt ℝ z p →
    (∀ j, dz j = p.1 • dirDeriv (coordDir n j) z p) →
    (∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (z q)
      (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x)) →
    simonPhysicalTestedBalance A D v hk a b H 0 u 0 p / p.1^(k-1) = Q (z p, dz))

include hg hU h0 hv chart hk₂ hk hmin hξ hQ hδ hPhysical in
set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem degreeOneAffine_smooth (T : SimonTranslationTrial A hs k n R)
    {p : Point n} (hp : p ∈ cylinder n R) :
    Q 0 = 0 ∧ fderiv ℝ Q 0 (T.jetInput D e hm p, T.baseInput D e hm p) =
      ⟪p.1^2 • degreeOneOp k T.label p, u⟫_ℝ := by
  let Z : DegreeOneChartInput D b₀ n s × (Fin (n+1) → DegreeOneChartInput D b₀ n s) := (T.jetInput D e hm p, T.baseInput D e hm p)
  let F (t : ℝ) := simonPhysicalTestedBalance A D v hk (t • T.center) (t • T.label)
    (t • T.field) 0 u 0 p / p.1^(k-1)
  have hopen : IsOpen (cylinder n R) := (cylinderOpens n R).isOpen
  have hjet := (T.jetInput_derivative D e hm hp 0).1
  have hscale : ∀ᶠ t : ℝ in 𝓝 0, ‖t • T.jetInput D e hm p‖ < δ :=
    degreeOneAffine_amplitude_small (X := DegreeOneChartInput D b₀ n s) hδ (T.jetInput D e hm p)
  have hF : F =ᶠ[𝓝 (0 : ℝ)] fun t => Q (t • Z) := by
    filter_upwards [hscale] with t ht
    have hd : DifferentiableAt ℝ (t • T.jetInput D e hm) p := hjet.const_smul t
    have hdZ (j : Fin (n+1)) : (t • T.baseInput D e hm p) j =
        p.1 • dirDeriv (coordDir n j) (t • T.jetInput D e hm) p := by
      rw [Pi.smul_apply, (T.jetInput_derivative D e hm hp j).2,
        degreeOneAffine_dirDeriv_smul hjet t (coordDir n j), smul_comm t p.1]
    have hz : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ ((t • T.jetInput D e hm) q)
        (fun i x => simonTranslationCovariantTrialJet A (t • T.center) (t • T.label) (t • T.field)
          q (D.index i) x) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      simp only [Pi.smul_apply, simonTranslationCovariantTrialJet_smul]
      exact (T.represents_jetInput D e hm ξ hξ hq).smul t
    exact hPhysical _ _ _ (t • T.jetInput D e hm) p (t • T.baseInput D e hm p)
      hp.1.1 ht hd hdZ hz
  have hF0 : F 0 = 0 := by
    let β : chart.domain := ⟨0, chart.zero_mem⟩
    have hβ : v β.val = (chart.height β).val := hv.trans chart.height_zero.symm
    have hcoef (c : Fin ((n+1)+1)) : simonPhysicalAmplitudeCoefficient A D v hk
        (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k) 0 0 u 0 c = 0 :=
      funext (hg.degreeOneCoefficient_constantCylinder hU D hk 0 β.val h0
        (chart.height β) (chart.minimal β) hβ u c)
    simp only [F, zero_smul, simonPhysicalTestedBalance, hcoef, dirDeriv, fderiv_zero,
      zero_apply, Pi.zero_apply, Finset.sum_const_zero, sub_zero, zero_div]
  obtain ⟨hzero, hder⟩ := degreeOneAffine_zero_derivative hQ Z hF hF0
  obtain ⟨K, hK, hKR, W, ha, hb, hH⟩ := exists_simonCompactJacobiTest_germ
    hopen T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel
    T.smoothFieldChart T.heightSection_eq T.high hp
  let η := SimonCompactJacobiTest.zeroSection A
  have hlin := (hg.hasDerivAt_scaledPhysicalBalances hU h0 hv hmin hk₂ hk R hK hKR
    D W 0 u η SimonCompactJacobiTest.zeroSection_high p hp).2.1
  have he (t : ℝ) : simonPhysicalTestedBalance A D v hk (t • W.translation) (t • W.label)
      (t • W.field) 0 u 0 p / p.1^(k-1) = F t :=
    congrArg (· / p.1^(k-1)) (degreeOnePhysicalBalance_congr_germ D hk
      (ha.mono fun _ h => congrArg (t • ·) h) (hb.mono fun _ h => congrArg (t • ·) h)
      (hH.mono fun _ h => congrArg (t • ·) h) u)
  have hlin' : HasDerivAt F ⟪p.1^2 • degreeOneOp k T.label p, u⟫_ℝ 0 := by
    rw [← degreeOneOp_congr_germ hb]
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm)
  exact ⟨hzero, hder.unique hlin'⟩

include hg hU h0 hv chart hk₂ hk hmin hξ hQ hδ hPhysical in
set_option maxHeartbeats 1400000 in
/-- The normalized degree-one Euler map has zero constant term. Its linear
part on a genuine weak two-jet is the scaled degree-one model operator.
Only the finite base jet at the chosen positive-radius point is approximated. -/
theorem HasSimonGaugeModelGeometry.weakDegreeOneAffine
    (T : SimonWeakTranslationTrial A k n (s+3) R) {p : Point n} (hp : p ∈ cylinder n R) :
    Q 0 = 0 ∧ fderiv ℝ Q 0 (D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p) =
      ⟪p.1^2 • degreeOneOp k T.label p, u⟫_ℝ := by
  obtain ⟨S, hS, hmodel⟩ := exists_degreeOneAffine_approximants (hs := hs) T D e hm hp
  have hSmooth (j : ℕ) := degreeOneAffine_smooth hg hU h0 hv chart hk₂ hk hmin e hm ξ hξ u Q hQ hδ hPhysical (S j) hp
  refine ⟨(hSmooth 0).1, ?_⟩
  have hleft := (fderiv ℝ Q 0).continuous.continuousAt.tendsto.comp hS
  have hpair : Continuous (fun x : linkDegreeOneSubspace A k => ⟪x,u⟫_ℝ) :=
    continuous_id.inner (continuous_const (y := u))
  have hright := hpair.continuousAt.tendsto.comp hmodel
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun j => (hSmooth j).2.symm))

end Affine

end
end Schauder.Analyticity
