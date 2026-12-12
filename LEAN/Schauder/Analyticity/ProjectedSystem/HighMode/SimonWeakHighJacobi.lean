import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationHighDensity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineTaylor
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialBlocks
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM

/-! # The scaled model Jacobi operator on weak high heights -/

namespace Schauder.Analyticity
open Filter Set
open scoped ContDiff Topology
noncomputable section

variable {l d n s k : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) [CompactSpace Γ]
  (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

open private jacobi_pair_image_unique from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM
open private simonHighL2Space_isClosed from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2
open private taylorSum_cylinder_jets from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineTaylor
open private traceLift_dirDeriv_comp_clm traceLift_dirDeriv_dirDeriv_comp_clm
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-- The order-zero negative angular Jacobi image, evaluated on the original height. -/
def simonWeakNegativeJacobi (hs₂ : 2 ≤ s) : LinkSobolev A s →L[ℝ] LinkSobolev A 0 :=
  (exists_unshifted_linkJacobiCLM A hs 0).choose.comp (lowerLinkSobolevCLM A hs₂)

omit [CompactSpace Γ] in
theorem simonWeakNegativeJacobi_smooth (hs₂ : 2 ≤ s) (u : SmoothNormalSection A) :
    simonWeakNegativeJacobi A hs hs₂ (smoothLinkSobolev A hs s u) =
      smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u) := by
  unfold simonWeakNegativeJacobi
  rw [ContinuousLinearMap.comp_apply, lowerLinkSobolevCLM_smoothLinkSobolev]
  apply jacobi_pair_image_unique A hs (by decide : 2 ≤ 2)
    ((exists_unshifted_linkJacobiCLM A hs 0).choose_spec.choose_spec.2.1 _)
  apply has_jacobi_value_smoothLinkSobolev
  intro i x
  simpa only [neg_zero, zero_smul, zero_sub] using simonNegativeLinkJacobi_chart A hs u i x

/-- At positive radius this is the model side of the weak high equation,
with the same radial factor and the same angular sign as the smooth operator. -/
def simonWeakScaledHighJacobi (hs₂ : 2 ≤ s) (k : ℕ)
    (h : Point n → LinkSobolev A s) (p : Point n) : LinkJetL2 A 0 :=
  p.1 • ((lowerLinkSobolevCLM A (Nat.zero_le s) (translationOp k h p)).val -
    (p.1 ^ 2)⁻¹ • (simonWeakNegativeJacobi A hs hs₂ (h p)).val)

private theorem translationOp_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Point n → E} {p : Point n} (h : u =ᶠ[𝓝 p] v) :
    translationOp k u p = translationOp k v p := by
  have hd (w) : dirDeriv w u =ᶠ[𝓝 p] dirDeriv w v :=
    h.fderiv.mono fun _ he => congrArg (fun f : Point n →L[ℝ] E => f w) he
  have hdd (w) : dirDeriv w (dirDeriv w u) p = dirDeriv w (dirDeriv w v) p :=
    congrArg (fun f : Point n →L[ℝ] E => f w) (hd w).fderiv_eq
  simp only [translationOp,hdd,(hd _).eq_of_nhds]

omit [CompactSpace Γ] in
theorem simonWeakScaledHighJacobi_congr_germ (hs₂ : 2 ≤ s)
    {u v : Point n → LinkSobolev A s} {p : Point n} (h : u =ᶠ[𝓝 p] v) :
    simonWeakScaledHighJacobi A hs hs₂ k u p = simonWeakScaledHighJacobi A hs hs₂ k v p := by
  simp only [simonWeakScaledHighJacobi, translationOp_congr_germ (k := k) h, h.eq_of_nhds]

theorem simonWeakScaledHighJacobi_smooth (hs₂ : 2 ≤ s) {R : ℝ}
    (T : SimonTranslationTrial A hs k n R) {p : Point n} (hp : p ∈ cylinder n R) :
    simonWeakScaledHighJacobi A hs hs₂ k (T.sobolevHeight s) p =
      simonScaledHighJacobi A hs k T.heightSection p := by
  let L := (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hloc : (L ∘ T.sobolevHeight s) =ᶠ[𝓝 p] fun y =>
      (smoothLinkSobolev A hs 0 (T.heightSection y)).val := by
    filter_upwards [hopen.mem_nhds hp] with y hy
    change (lowerLinkSobolevCLM A _ (T.sobolevHeight s y)).val = _
    rw [T.sobolevHeight_eq_smoothLinkSobolev s hy, lowerLinkSobolevCLM_smoothLinkSobolev]
  have hsm : ContDiffAt ℝ 2 (T.sobolevHeight s) p :=
    ((T.smooth_sobolevHeight s).of_le (by simp)).contDiffAt (hopen.mem_nhds hp)
  have hOp : translationOp k (L ∘ T.sobolevHeight s) p = L (translationOp k (T.sobolevHeight s) p) := by
    simp only [translationOp, traceLift_dirDeriv_dirDeriv_comp_clm L _ _ hsm,
      traceLift_dirDeriv_comp_clm L _ (hsm.differentiableAt (by decide)), map_add, map_smul, map_sum]
  change p.1 • (L _ - _ • _) = p.1 • (_ - _ • _)
  rw [← hOp, translationOp_congr_germ (k := k) hloc,
    T.sobolevHeight_eq_smoothLinkSobolev s hp, simonWeakNegativeJacobi_smooth]

omit [CompactSpace Γ] in
theorem simonWeakNegativeJacobi_high (hs₂ : 2 ≤ s) (hmin : is_minimal_spherical_link A)
    {z : LinkSobolev A s} (hz : is_high_link_section A k z) :
    (simonWeakNegativeJacobi A hs hs₂ z).val ∈ simonHighL2Space A k := by
  obtain ⟨u,hu,hlim⟩ := exists_tendsto_smooth_high hs hz
  have hJ := (continuous_subtype_val.comp (simonWeakNegativeJacobi A hs hs₂).continuous).continuousAt.tendsto.comp hlim
  apply (simonHighL2Space_isClosed (A := A) k).mem_of_tendsto hJ
  apply Eventually.of_forall
  intro j
  change (simonWeakNegativeJacobi A hs hs₂ (smoothLinkSobolev A hs s (u j))).val ∈ _
  rw [simonWeakNegativeJacobi_smooth]
  refine ⟨Subtype.property _, (simonModel_high_iff_orthogonal A _).mp ?_⟩
  apply simonNegativeLinkJacobi_high A hs hmin
  simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hu j

theorem SimonWeakTranslationTrial.scaledHighJacobi_mem {R : ℝ}
    (T : SimonWeakTranslationTrial A k n s R) (hs₂ : 2 ≤ s) (hmin : is_minimal_spherical_link A)
    {p : Point n} (hp : p ∈ cylinder n R) :
    simonWeakScaledHighJacobi A hs hs₂ k T.height p ∈ simonHighL2Space A k := by
  have ho : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨h₁,h₂⟩ := high_base_jets_of_high hs ho T.high T.contDiffOn_height hp
  let L := (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
  have hmem (x : LinkSobolev A s) (hx : is_high_link_section A k x) : L x ∈ simonHighL2Space A k :=
    ⟨(lowerLinkSobolevCLM A _ x).property, (simonModel_high_iff_orthogonal A _).mp hx⟩
  let V := simonHighL2Space A k
  apply V.smul_mem
  apply V.sub_mem _ (V.smul_mem _ (simonWeakNegativeJacobi_high A hs hs₂ hmin (T.high p hp)))
  change L (translationOp k T.height p) ∈ V
  simp only [translationOp,map_add,map_smul,map_sum]
  exact V.add_mem (V.add_mem (hmem _ (h₂ _ _)) (V.smul_mem _ (hmem _ (h₁ _))))
    (Submodule.sum_mem V fun i _ => hmem _ (h₂ (tangentDir i) _))

omit [CompactSpace Γ] in
theorem continuous_simonWeakScaledHighJacobi_taylor (hs₂ : 2 ≤ s) (p : Point n) :
    Continuous (fun c : SimonBaseTaylorIndex n → LinkSobolev A s =>
      simonWeakScaledHighJacobi A hs hs₂ k (simonBaseTaylorSum p c) p) := by
  have hf (v w : Point n) := continuous_simonBaseTaylorSum_twoJet (E := LinkSobolev A s) p v w
  have hr := hf (radialDir n) (radialDir n)
  have hsum : Continuous (fun c : SimonBaseTaylorIndex n → LinkSobolev A s => ∑ i : Fin n,
      dirDeriv (tangentDir i) (dirDeriv (tangentDir i) (simonBaseTaylorSum p c)) p) :=
    continuous_finsetSum _ fun i _ => (hf (tangentDir i) (tangentDir i)).2.2
  have hO : Continuous (fun c : SimonBaseTaylorIndex n → LinkSobolev A s =>
      translationOp k (simonBaseTaylorSum p c) p) :=
    (hr.2.2.add (hr.2.1.const_smul (((k:ℝ)-1)/p.1))).add hsum
  have hL := ((linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))).continuous.comp hO
  have hJ := ((linkSobolevSubspace A 0).subtypeL.comp (simonWeakNegativeJacobi A hs hs₂)).continuous.comp hr.1
  exact (hL.sub (hJ.const_smul ((p.1^2)⁻¹))).const_smul p.1

omit [CompactSpace Γ] in
theorem simonWeakScaledHighJacobi_taylor (hs₂ : 2 ≤ s) {p : Point n} {h : Point n → LinkSobolev A s}
    (hh : ContDiffAt ℝ 2 h p) :
    simonWeakScaledHighJacobi A hs hs₂ k (simonBaseTaylorSum p (simonBaseTaylorCoefficients h p)) p =
      simonWeakScaledHighJacobi A hs hs₂ k h p := by
  obtain ⟨hv,_,_,ho⟩ := taylorSum_cylinder_jets (k := k) hh
  simp only [simonWeakScaledHighJacobi, hv, ho]

end
end Schauder.Analyticity
