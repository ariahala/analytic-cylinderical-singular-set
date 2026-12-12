import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedArguments
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedRange
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHigh
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedLow

/-! # The three physical sources as one analytic function of the eight weighted fields -/

namespace Schauder.Analyticity
open Set Module
open scoped ENNReal NNReal
noncomputable section

variable {l d k n s t : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024

/-- Identification of all three components, including the signed angular weak pairing
for the high source and the signed Euler sources in both low modes. -/
def SimonWeakTranslationTrial.IsPhysicalMixedSource {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < s)
    (p : Point n) (q : SimonMixedSourceRange A k s) : Prop :=
  T.IsPhysicalHighSource hs D v hk ht p (lowerLinkJet A (Nat.zero_le s) q.1.val) ∧
  q.2 = (simonTranslationSource A hs D v hk hl hc T.center T.label (T.physicalHeight hs ht) p,
    simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs ht) p)

open private mixedToSharp mixedToSharp_apply from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedArguments

private theorem analytic_flat_projected_pair
    {X Y E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] G) (M : X →L[ℝ] Y) {H : Y → E} {L : Y → F}
    (haH : AnalyticAt ℝ H 0) (hH₀ : H 0 = 0) (hdH : fderiv ℝ H 0 = 0)
    (haL : AnalyticAt ℝ L 0) (hL₀ : L 0 = 0) (hdL : fderiv ℝ L 0 = 0) :
    let V := fun x => (P (H (M x)), L (M x))
    AnalyticAt ℝ V 0 ∧ V 0 = 0 ∧ fderiv ℝ V 0 = 0 := by
  let G₀ := fun y => (P (H y), L y)
  have ha : AnalyticAt ℝ G₀ 0 := ((P.analyticAt _).comp haH).prod haL
  have hdh := haH.differentiableAt.hasFDerivAt
  have hdl := haL.differentiableAt.hasFDerivAt
  rw [hdH] at hdh
  rw [hdL] at hdl
  have hH : HasFDerivAt (fun y => P (H y)) (0 : Y →L[ℝ] G) 0 := by
    simpa only [ContinuousLinearMap.comp_zero,Function.comp_def] using P.hasFDerivAt.comp 0 hdh
  have hd : HasFDerivAt (𝕜 := ℝ) G₀ 0 0 := hH.prodMk hdl
  have ha' : AnalyticAt ℝ G₀ (M 0) := by simpa only [map_zero] using ha
  have hd' : HasFDerivAt (𝕜 := ℝ) G₀ 0 (M 0) := by simpa only [map_zero] using hd
  exact ⟨ha'.comp (M.analyticAt 0), Prod.ext (by simp [hH₀]) (by simp [hL₀]),
    by simpa only [ContinuousLinearMap.zero_comp,Function.comp_def,G₀] using (hd'.comp 0 M.hasFDerivAt).fderiv⟩

/-- A single analytic source function represents the physical equations of every small
weak trial at every point of the open cylinder. It vanishes to second order at the model. -/
theorem HasSimonGaugeModelGeometry.exists_analyticMixedJetSource
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((t+3:ℕ):ℝ)) :
    ∃ (F : SimonMixedArguments A k n (t+3) → SimonMixedSourceRange A k (t+3)) (δ : ℝ≥0),
      0 < δ ∧ AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      ∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n (t+3) R),
        T.mixedSeminorm α < (δ:ℝ≥0∞) → ∀ p ∈ cylinder n R,
        T.IsPhysicalMixedSource hs D v hk hl hc ht p (F (T.mixedArguments p)) := by
  have hm : finrank ℝ (Vec l) < 2*((t+1:ℕ):ℝ) := by
    have h := ht
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨H,haH,hH₀,hdH,hhigh,ε,hε,hPhysH⟩ :=
    hg.exists_analyticMixedHighSource chart D hU h₀ hv (by omega) hk hc.1 hint ht
  obtain ⟨L,η,hη,haL,hL₀,hdL,hPhysL⟩ :=
    hg.exists_analyticMixedLowSource hU h₀ hv chart D hk hl hc hint hm
  let S := simonPhysicalHighSobolevSpace A k (t+3)
  let P := S.orthogonalProjectionOnto
  have fixH x : (P (H x)).val = H x := by
    let u : S := ⟨H x,(mem_simonPhysicalHighSobolevSpace_iff A _).2 (hhigh x)⟩
    exact congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self u)
  let M := mixedToSharp A k n t
  obtain ⟨ha,hz,hd⟩ := analytic_flat_projected_pair P M haH hH₀ hdH haL hL₀ hdL
  refine ⟨fun x => (P (H (M x)), L (M x)), min ε η,lt_min hε hη,ha,hz,hd,?_⟩
  intro α R T hT p hp
  have he : T.mixedSeminorm α < (ε:ℝ≥0∞) := hT.trans_le (by exact_mod_cast min_le_left ε η)
  have hη' : T.mixedSeminorm α < (η:ℝ≥0∞) := hT.trans_le (by exact_mod_cast min_le_right ε η)
  simp only [M,mixedToSharp_apply,SimonWeakTranslationTrial.IsPhysicalMixedSource,fixH]
  exact ⟨hPhysH α T he p hp,hPhysL α T hη' p hp⟩

end
end Schauder.Analyticity
