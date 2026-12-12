import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceMomentIdentity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentitySmooth
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceVector

/-! # Identification of the physical translation source on the cylinder -/
namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace Topology
noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {ι : Type*} [Fintype ι]

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1200

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On one ball of chart inputs, the Gram-normalized Euler divergence is the
physical source of every smooth trial, with its sign and radial term. -/
theorem HasSimonGaugeModelGeometry.exists_translationSource_eq_gramEuler
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{(m:ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (heval : ∀ i z, z ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r →
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a)
    (M : Fin (n+1) → Fin (finrank ℝ (Vec d)) → SimonFluxChartInputs D ι m → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ j i, AnalyticOnNhd ℝ (M j i) (ball 0 δ) ∧ M j i 0 = 0 ∧ fderiv ℝ (M j i) 0 = 0)
    (hM : ∀ j i u, ‖u‖ < δ →
      (∀ c x, x ∈ closedBall (D.center c) (D.radius c) → ∀ a,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u c a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u c a)) →
      M j i u = simonTranslationTaylorMoment D v hk j (stdOrthonormalBasis ℝ (Vec d) i)
        (fun c x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u c) x)) :
    ∃ η > (0:ℝ), ∀ {R : ℝ} (T : SimonTranslationTrial A hs k n R)
      (u : Point n → SimonFluxChartInputs D ι m) (du : Point n → Fin (n+1) → SimonFluxChartInputs D ι m),
      (∀ p ∈ cylinder n R, ‖u p‖ < η) →
      (∀ p ∈ cylinder n R, RepresentsTranslationJet D hm e (u p)
        (fun i x => simonTranslationCovariantTrialJet A T.center T.label T.field p (D.index i) x)) →
      (∀ p ∈ cylinder n R, ∀ j, DifferentiableAt ℝ u p ∧ du p j = p.1 • dirDeriv (coordDir n j) u p) →
      ∀ p ∈ cylinder n R, simonTranslationSource A hs D v hk hl hc T.center T.label T.field p =
        simonTranslationDivergenceGram A hs hl hc
          (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) (u p,du p)) := by
  classical
  have hder j i : HasFDerivAt (𝕜 := ℝ) (M j i) 0 0 := by
    rw [← (hA j i).2.2]
    exact ((hA j i).1 0 (mem_ball_self hδ)).differentiableAt.hasFDerivAt
  choose t ht hW using fun j i => exists_radius_translationWeightedFluxRemainder_eq D v hk hm e j
    (stdOrthonormalBasis ℝ (Vec d) i) hr F hF heval (M j i) hδ (hA j i).2.1 (hder j i) (hM j i)
  have hnear : ∀ᶠ x : SimonFluxChartInputs D ι m in 𝓝 0, ∀ j i, x ∈ ball 0 (t j i) :=
    eventually_all.2 fun j => eventually_all.2 fun i => ball_mem_nhds 0 (ht j i)
  obtain ⟨η,hη,hall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  intro R T u du hsmall hrep hdu p hp
  have hdiff j i : DifferentiableAt ℝ (M j i) (u p) :=
    ((hA j i).1 _ (mem_ball_zero_iff.mpr ((hsmall p hp).trans_le (min_le_right _ _)))).differentiableAt
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have heq j i : simonTranslationWeightedFluxRemainder D v hk T.center T.label T.field j
      (stdOrthonormalBasis ℝ (Vec d) i) =ᶠ[𝓝 p] fun q => q.1^l * M j i (u q) := by
    filter_upwards [hOpen.mem_nhds hp] with q hq
    have htq := mem_ball_zero_iff.mp (hall (u q)
      (mem_ball_zero_iff.mpr ((hsmall q hq).trans_le (min_le_left _ _))) j i)
    simpa only [show k-1=l by omega] using hW j i T.center T.label T.field q (u q) htq (hrep q hq)
  rw [hg.translationSource_eq_neg_radial_add_divergence_of_basisMoments hU h₀ hv hc (by omega) hk
    D chart hOpen T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart
    T.heightSection_eq T.high hp hp.1.1 (fun j i q => M j i (u q)) heq
    (fun j i => (hdiff j i).comp p (hdu p hp 0).1), simonTranslationDivergenceGram_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun c : ℝ => c • stdOrthonormalBasis ℝ (Vec d) i)
  rw [show du p = fun j => p.1 • dirDeriv (coordDir n j) u p from funext (fun j => (hdu p hp j).2)]
  symm
  have hscalar : ((k-1 : ℕ) : ℝ) = (l : ℝ) := congrArg Nat.cast (show k-1=l by omega)
  exact (simonScaledEulerFlux_eq_weightedMomentDivergence (E := SimonFluxChartInputs D ι m)
    (k-1) (fun j => M j i) u (fun j q => M j i (u q))
    (hdu p hp 0).1 (fun j => hdiff j i) (fun _ => Filter.EventuallyEq.rfl)).trans
    (congrArg (fun c : ℝ => c * M 0 i (u p) +
      p.1 * ∑ j, dirDeriv (coordDir n j) (fun q => M j i (u q)) p) hscalar)

end
end Schauder.Analyticity
