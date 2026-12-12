import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedLowEuler
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneMoments
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOnePhysical
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneAffine
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneTaylor
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet

/-! # The physical degree-one source is a signed Taylor remainder -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 768 in
set_option cleanup.letToHave false in
/-- The order-one Taylor subtraction of the normalized Euler map agrees
with the original signed degree-one source of a weakly differentiated trial
at each positive-radius point with sufficiently small represented chart jet. -/
theorem HasSimonGaugeModelGeometry.exists_weakDegreeOneSource_eq_analyticChartTaylorRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z) :
    let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s + 1)
    let ht : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < ((s + 3 : ℕ) : ℝ) := by
      have hd := hm
      push_cast at hd ⊢
      linarith only [hd]
    ∃ (F : X × (Fin (n + 1) → X) → linkDegreeOneSubspace A k) (δ : ℝ),
      0 < δ ∧ AnalyticAt ℝ F 0 ∧
      ∀ {R : ℝ} (T : SimonWeakTranslationTrial A k n (s + 3) R) {p : Point n},
        p ∈ cylinder n R →
        let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p
        ‖Z.1‖ < δ →
        simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs ht) p =
          -(F Z - F 0 - fderiv ℝ F 0 Z) := by
  classical
  intro X ht
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let Y := X × (Fin (n + 1) → X)
  obtain ⟨δ, hδ, hMoments⟩ := hg.exists_weakDegreeOneMoments_on_ball chart D hk hmin hint hm ξ
  choose M hM hMrep using hMoments
  let Q (u : E) : Y → ℝ := simonScaledEulerFlux k (fun j => M u j.succ) (M u 0)
  let F (z : Y) : E := simonJacobiCurrentVector (fun u => Q u z)
  have hQ (u : E) : AnalyticAt ℝ (Q u) 0 :=
    analyticAt_simonScaledEulerFlux k (fun j => M u j.succ) (M u 0)
      (fun j => hM u j.succ 0 (mem_ball_self hδ)) (hM u 0 0 (mem_ball_self hδ))
  have hdQ (u : E) : DifferentiableAt ℝ (Q u) 0 := (hQ u).differentiableAt
  have hF : AnalyticAt ℝ F 0 :=
    (contDiffAt_simonJacobiCurrentVector (m := ω) (F := fun z u => Q u z)
      (fun u => (hQ u).contDiffAt)).analyticAt
  have hPhysical (u : E) (a : Point n → Vec d) (b : Point n → E)
      (H : Point n → C(Γ, Vec d)) (z : Point n → X) (p : Point n) (dz : Fin (n + 1) → X)
      (hp : 0 < p.1) (hz : ‖z p‖ < δ) (hdz₀ : DifferentiableAt ℝ z p)
      (hdz : ∀ j, dz j = p.1 • dirDeriv (coordDir n j) z p)
      (hRep : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (z q)
        (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x)) :
      simonPhysicalTestedBalance A D v hk a b H 0 u 0 p / p.1 ^ (k - 1) = Q u (z p,dz) := by
    have hNear : ∀ᶠ q in 𝓝 p, ‖z q‖ < δ := hdz₀.continuousAt.norm.eventually (gt_mem_nhds hz)
    refine normalizedDegreeOneBalance_eq_scaledEulerFlux D v hk hm ξ a b H u z p dz hp hdz₀ hdz (M u)
      (fun j => (hM u j.succ (z p) (mem_ball_zero_iff.mpr hz)).differentiableAt) ?_
    filter_upwards [hNear, hRep] with q hq hqr
    exact ⟨hqr, fun c => hMrep u c (z q) _ hq hqr⟩
  refine ⟨F, δ, hδ, hF, ?_⟩
  intro R T p hp Z hSmall
  let Zfun := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label
  have hn : ∀ᶠ q in 𝓝 p, q ∈ cylinder n R := (cylinderOpens n R).isOpen.mem_nhds hp
  have hRep : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (Zfun q).1
      (fun i x => simonTranslationCovariantTrialJet A T.center T.label
        (T.physicalHeight hs ht) q (D.index i) x) :=
    hn.mono fun _ hq => T.represents_weakTranslationJetInput hs D e hm ξ hξ hq
  have hDer (j : Fin (n+1)) := D.weakTranslationDivergenceInput_derivative hs e hm
    T.height T.center T.label hp (T.contDiffOn_center.contDiffAt hn) (T.contDiffOn_label.contDiffAt hn)
    T.contDiffOn_divided j
  have hEuler (u : E) := hPhysical u T.center T.label (T.physicalHeight hs ht) (fun q => (Zfun q).1)
    p (Zfun p).2 hp.1.1 hSmall (hDer 0).1 (fun j => (hDer j).2) hRep
  have hAffine (u : E) := hg.weakDegreeOneAffine (D := D) hU h0 hv chart hk₂ hk hmin e hm ξ hξ
    u (Q u) (hdQ u) hδ (hPhysical u) T hp
  have hQ₀ (u : E) : Q u 0 = 0 := (hAffine u).1
  have hF₀ : F 0 = 0 := by
    simp only [F, simonJacobiCurrentVector, hQ₀, zero_smul, Finset.sum_const_zero]
  have hF₁ : fderiv ℝ F 0 Z = p.1 ^ 2 • degreeOneOp k T.label p := by
    change fderiv ℝ (fun z => simonJacobiCurrentVector (fun u => Q u z)) 0 Z = _
    rw [fderiv_simonJacobiCurrentVector_apply (F := fun z u => Q u z) hdQ]
    exact (congrArg (fun f : E → ℝ => simonJacobiCurrentVector f)
      (funext fun u => (hAffine u).2)).trans (simonJacobiCurrentVector_inner _)
  have hEulerVector : simonDegreeOneEuler A hs D v hk T.center T.label (T.physicalHeight hs ht) p = F Z :=
    congrArg (fun f : E → ℝ => simonJacobiCurrentVector f) (funext hEuler)
  rw [simonDegreeOneSource, hEulerVector, hF₀, sub_zero, hF₁, neg_sub]

/-- The order-one Taylor subtraction of the normalized Euler map agrees
with the original signed degree-one source of a weakly differentiated trial
at each positive-radius point with sufficiently small represented chart jet. -/
theorem HasSimonGaugeModelGeometry.exists_weakDegreeOneSource_eq_chartTaylorRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z) :
    let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s + 1)
    let ht : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < ((s + 3 : ℕ) : ℝ) := by
      have hd := hm
      push_cast at hd ⊢
      linarith only [hd]
    ∃ (F : X × (Fin (n + 1) → X) → linkDegreeOneSubspace A k) (δ : ℝ),
      0 < δ ∧ ContDiffAt ℝ 2 F 0 ∧
      ∀ {R : ℝ} (T : SimonWeakTranslationTrial A k n (s + 3) R) {p : Point n},
        p ∈ cylinder n R →
        let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p
        ‖Z.1‖ < δ →
        simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs ht) p =
          -(F Z - F 0 - fderiv ℝ F 0 Z) := by
  intro X ht
  obtain ⟨F, δ, hδ, hF, hId⟩ := hg.exists_weakDegreeOneSource_eq_analyticChartTaylorRemainder
    chart D hU h0 hv hk₂ hk hmin hint e hm ξ hξ
  let _ := finiteDimensional_linkDegreeOneSubspace A hs k
  exact ⟨F, δ, hδ, hF.contDiffAt, hId⟩

end
end Schauder.Analyticity
