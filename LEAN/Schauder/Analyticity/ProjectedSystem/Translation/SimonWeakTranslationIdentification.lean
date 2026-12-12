import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationBalance
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffine
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet

/-! # Identification of the physical translation source on weak mixed-space triples -/
namespace Schauder.Analyticity
open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace InnerProductSpace Topology
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1400
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 2400000

/-- On a uniform neighborhood of the zero jet, the weighted divergence of the
angular Taylor remainder is the physical translation source for every weak
mixed-space trial, evaluated on its continuous geometric representative. -/
theorem HasSimonGaugeModelGeometry.exists_weakTranslationSource_eq_gramEuler
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{((s+1:ℕ):ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (heval : ∀ i z, z ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r →
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a)
    (M : Fin (n+1) → Fin (finrank ℝ (Vec d)) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ j i, AnalyticOnNhd ℝ (M j i) (ball 0 δ) ∧ M j i 0 = 0 ∧ fderiv ℝ (M j i) 0 = 0)
    (hM : ∀ j i u, ‖u‖ < δ →
      (∀ c x, x ∈ closedBall (D.center c) (D.radius c) → ∀ a,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u c a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u c a)) →
      M j i u = simonTranslationTaylorMoment D v hk j (stdOrthonormalBasis ℝ (Vec d) i)
        (fun c x => chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (u c) x)) :
    ∃ η > (0:ℝ), ∀ {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R),
      let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label
      (∀ p ∈ cylinder n R, ‖(Z p).1‖ < η) →
      ∀ p ∈ cylinder n R, simonTranslationSource A hs D v hk hl hc T.center T.label
        (T.physicalHeight hs (by push_cast at hm ⊢; linarith only [hm])) p =
          simonTranslationDivergenceGram A hs hl hc
            (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) (Z p)) := by
  classical
  let E := stdOrthonormalBasis ℝ (Vec d)
  let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)
  choose t ht c L h using fun j i =>
    exists_weakTranslationFullMoment_affinePart D v hk hm ξ j (E i) hr F hF heval
  have hnear : ∀ᶠ x : X in 𝓝 0, ∀ (j : Fin (n+1)) (i : Fin (finrank ℝ (Vec d))), x ∈ ball 0 (t j i) :=
    eventually_all.2 fun j => eventually_all.2 fun i => ball_mem_nhds 0 (ht j i)
  obtain ⟨η,hη,hall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let ε := min η δ
  have hε : 0 < ε := lt_min hη hδ
  have hfull j i (x : X) (hx : ‖x‖ < ε)
      (hreal : ∀ a y, y ∈ closedBall (D.center a) (D.radius a) → ∀ t,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)) :
      simonWeakTranslationFullMoment D v hk hm ξ j (E i) x = c j i + L j i x + M j i x := by
    have ht' := mem_ball_zero_iff.mp (hall x (mem_ball_zero_iff.mpr (hx.trans_le (min_le_left _ _))) j i)
    exact (h j i x ht' hreal).trans (congrArg (c j i + L j i x + ·)
      (hM j i x (hx.trans_le (min_le_right _ _)) hreal).symm)
  have hder j i : HasFDerivAt (𝕜 := ℝ) (M j i) 0 0 := by
    rw [← (hA j i).2.2]
    exact ((hA j i).1 0 (mem_ball_self hδ)).differentiableAt.hasFDerivAt
  refine ⟨ε,hε,?_⟩
  intro R T Z hsmall p hp
  have hop : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have htop : (finrank ℝ (Vec l):ℝ)/2 + 2 < ((s+3:ℕ):ℝ) := by push_cast at hm ⊢; linarith only [hm]
  let H := T.physicalHeight hs htop
  have hrep q (hq : q ∈ cylinder n R) : RepresentsTranslationJet D hm ξ (Z q).1
      (fun i x => simonTranslationCovariantTrialJet A T.center T.label H q (D.index i) x) :=
    T.represents_weakTranslationJetInput hs D e hm ξ hξ hq
  have hd (j) := D.weakTranslationDivergenceInput_derivative hs e hm T.height T.center T.label hp
    (T.contDiffOn_center.contDiffAt (hop.mem_nhds hp)) (T.contDiffOn_label.contDiffAt (hop.mem_nhds hp))
    T.contDiffOn_divided j
  apply translationSource_eq_gram_of_balance
  intro i
  let C j := simonPhysicalAmplitudeCoefficient A D v hk T.center T.label H (E i) 0 0 (Fin.succ j)
  have hC (j) : C j =ᶠ[𝓝 p] fun q => q.1^l * (c j i + L j i (Z q).1 + M j i (Z q).1) := by
    filter_upwards [hop.mem_nhds hp] with q hq
    have hf := translationAmplitudeCoefficient_eq_fullMoment_of_rep D v hk hm ξ
      T.center T.label H q (Z q).1 (hrep q hq) j (E i) 1
    have hunit : (1:ℝ) • (Z q).1 = (Z q).1 := by
      funext a t
      exact one_smul ℝ ((Z q).1 a t)
    rw [hunit] at hf
    simp only [one_smul] at hf
    exact hf.trans (by rw [show k-1=l by omega,hfull j i _ (hsmall q hq) (fun a y hy => (hrep q hq a y hy).1)])
  have hlin := hg.weakTranslationAffine hU h₀ hv chart D hk hl hc hm e ξ hξ i
    (fun j => c j i) (fun j => L j i) (fun j => M j i) (fun j => (hA j i).2.1)
    (fun j => hder j i) hε (fun j => hfull j i) T hp
  have hbal := scaled_translation_balance_of_affine_moment hp.1.1 hl hk (fun q => (Z q).1) (Z p).2
    (hd 0).1 (fun j => (hd j).2) C (fun j => c j i) (fun j => L j i) (fun j => M j i)
    (fun j => ((hA j i).1 _ (mem_ball_zero_iff.mpr ((hsmall p hp).trans_le (min_le_right _ _)))).differentiableAt) hC
  exact hbal.trans (congrArg (· + simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) (Z p)) hlin)

end
end Schauder.Analyticity
