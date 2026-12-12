import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementarySmoothData
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighJacobi
import Schauder.Geometry.Link.Jacobi.LinkGlobalJacobiEstimate
import Schauder.Geometry.Link.Spectral.LinkJacobiResolvent

/-! # Two angular derivatives from a weak Jacobi image -/

namespace Schauder.Analyticity

open Module Set
open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

open private exists_smoothNormalSection_of_weak_linkJacobi_smooth_forcing
  linkJacobi_eq_of_smooth_weak_solution from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementarySmoothData
open private jacobi_pair_image_unique from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM
open private combineNormalSections exists_sobolev_extension from Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

private theorem smooth_resolvent_image (shift : ℝ) (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0)
    (hR : ∀ f w, ⟪R f, shiftedJacobiCoreImage A hs shift w⟫_ℝ =
      ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hs shift w)⟫_ℝ)
    (f : SmoothNormalSection A) :
    ∃ u : SmoothNormalSection A, smoothLinkSobolev A hs 0 u = R (smoothLinkSobolev A hs 0 f) ∧
      ∀ i (p : (A.param i).source), (f.val (A.param i p.val)).val =
        shift • (u.val (A.param i p.val)).val - linkJacobiAt A u i p := by
  let g := combineNormalSections (-1) 0 f f
  have hg : smoothLinkSobolev A hs 0 g = -smoothLinkSobolev A hs 0 f := by
    simpa only [neg_one_smul,zero_smul,add_zero] using
      smoothLinkSobolev_linear_combination A hs 0 f f g (-1) 0 (fun _ => rfl)
  have hw (w : shiftedJacobiSmoothCore A hs shift) :
      0 * ⟪R (smoothLinkSobolev A hs 0 f), lowerLinkSobolevCLM A (Nat.zero_le 1)
          (shiftedJacobiCoreDomain A hs shift w)⟫_ℝ -
        ⟪R (smoothLinkSobolev A hs 0 f), shiftedJacobiCoreImage A hs shift w⟫_ℝ =
        ⟪smoothLinkSobolev A hs 0 g, lowerLinkSobolevCLM A (Nat.zero_le 1)
          (shiftedJacobiCoreDomain A hs shift w)⟫_ℝ := by
    rw [zero_mul,zero_sub,hR,hg,inner_neg_left]
  obtain ⟨u,hu⟩ := exists_smoothNormalSection_of_weak_linkJacobi_smooth_forcing A hs shift 0 _ g hw
  refine ⟨u,hu,?_⟩
  rw [← hu] at hw
  intro i p
  have h := linkJacobi_eq_of_smooth_weak_solution A hs shift 0 u g hw i p
  have hneg (θ : Γ) : (g.val θ).val = -(f.val θ).val := by
    change (((-1 : ℝ) • f.val θ + (0 : ℝ) • f.val θ) : sphericalNormalFiber Γ θ).val = _
    simp
  rw [hneg,zero_sub,neg_smul] at h
  rw [← neg_inj, ← h]
  abel

private theorem exists_shifted_resolvent_lift (m : ℕ) (shift : ℝ)
    (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0)
    (hR : ∀ f w, ⟪R f, shiftedJacobiCoreImage A hs shift w⟫_ℝ =
      ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hs shift w)⟫_ℝ) :
    ∃ K : LinkSobolev A m →L[ℝ] LinkSobolev A (m+2), ∀ f,
      lowerLinkSobolevCLM A (Nat.zero_le _) (K f) = R (lowerLinkSobolevCLM A (Nat.zero_le _) f) := by
  let _ : CompleteSpace (LinkSobolev A (m+2)) := (isClosed_closure :
    IsClosed (linkSobolevSubspace A (m+2) : Set (LinkJetL2 A (m+2)))).completeSpace_coe
  choose u hu hrep using smooth_resolvent_image A hs shift R hR
  obtain ⟨C,hC,hell⟩ := A.exists_global_shiftedJacobi_elliptic_estimate hs shift m
  let L := lowerLinkSobolevCLM A (Nat.zero_le m)
  let F (f : SmoothNormalSection A) := smoothLinkSobolev A hs (m+2) (u f)
  have hlow (f : SmoothNormalSection A) :
      lowerLinkSobolevCLM A (Nat.zero_le _) (F f) = R (L (smoothLinkSobolev A hs m f)) := by
    simp only [F,L,lowerLinkSobolevCLM_smoothLinkSobolev,hu]
  have hb (f : SmoothNormalSection A) : ‖F f‖ ≤ (C * (1+‖R.comp L‖)) * ‖smoothLinkSobolev A hs m f‖ := by
    have he := hell (u f) f (hrep f)
    simp only [← norm_smoothLinkSobolev A hs,hu] at he
    have h := (R.comp L).le_opNorm (smoothLinkSobolev A hs m f)
    simp only [ContinuousLinearMap.comp_apply,L,lowerLinkSobolevCLM_smoothLinkSobolev] at h
    calc
      ‖F f‖ ≤ C * (‖smoothLinkSobolev A hs m f‖ + ‖R (smoothLinkSobolev A hs 0 f)‖) := he
      _ ≤ C * (‖smoothLinkSobolev A hs m f‖ + ‖R.comp L‖ * ‖smoothLinkSobolev A hs m f‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right h ‖smoothLinkSobolev A hs m f‖) hC
      _ = _ := by ring
  have hlin (a b : ℝ) (f g : SmoothNormalSection A) :
      F (combineNormalSections a b f g) = a • F f + b • F g := by
    apply lowerLinkSobolevCLM_injective A hs (Nat.zero_le (m+2))
    rw [map_add,map_smul,map_smul,hlow,hlow,hlow,
      smoothLinkSobolev_linear_combination A hs m f g _ a b (fun _ => rfl),map_add,map_add]
    simp only [map_smul]
  obtain ⟨K,hK⟩ := exists_sobolev_extension hs m F hb hlin
  refine ⟨K,fun f => (denseRange_smoothLinkSobolev A hs m).induction_on f
    (p := fun z => lowerLinkSobolevCLM A (Nat.zero_le _) (K z) = R (L z))
    (isClosed_eq ((lowerLinkSobolevCLM A _).continuous.comp K.continuous) (R.continuous.comp L.continuous)) ?_⟩
  intro g
  rw [hK,hlow]

private theorem resolves_smooth_image (shift : ℝ) (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0)
    (hsym : R.IsSymmetric)
    (hR : ∀ f w, ⟪R f, shiftedJacobiCoreImage A hs shift w⟫_ℝ =
      ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hs shift w)⟫_ℝ)
    (u : SmoothNormalSection A) :
    R (shift • smoothLinkSobolev A hs 0 u + smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)) =
      smoothLinkSobolev A hs 0 u := by
  let v := combineNormalSections shift 1 u (simonNegativeLinkJacobi A hs u)
  have hv (i : Fin A.count) (x : (A.param i).source) :
      (v.val (A.param i x.val)).val = shift • (u.val (A.param i x.val)).val - linkJacobiAt A u i x := by
    change shift • _ + (1:ℝ) • ((simonNegativeLinkJacobi A hs u).val (A.param i x.val)).val = _
    rw [one_smul,simonNegativeLinkJacobi_chart,sub_eq_add_neg]
  let w : shiftedJacobiSmoothCore A hs shift := ⟨_,u,v,hv,rfl⟩
  have himg : shiftedJacobiCoreImage A hs shift w =
      shift • smoothLinkSobolev A hs 0 u + smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u) := by
    rw [shiftedJacobiCoreImage_apply]
    change smoothLinkSobolev A hs 0 v = _
    simpa only [one_smul] using smoothLinkSobolev_linear_combination A hs 0 u
      (simonNegativeLinkJacobi A hs u) v shift 1 (fun _ => rfl)
  apply ext_inner_left ℝ
  intro z
  rw [← himg]
  apply (hsym z (shiftedJacobiCoreImage A hs shift w)).symm.trans
  apply (hR z w).trans
  change ⟪z, lowerLinkSobolevCLM A (Nat.zero_le 1) (smoothLinkSobolev A hs 1 u)⟫_ℝ = _
  rw [lowerLinkSobolevCLM_smoothLinkSobolev]

include hs in
/-- A section whose unshifted negative Jacobi image lies in the same angular
Sobolev space gains two orders. The lift depends bounded-linearly on the
section and image, so the same estimate applies to all increments. -/
theorem exists_weakJacobiEllipticLift (m : ℕ) (hm : 2 ≤ m) :
    ∃ K : (LinkSobolev A m × LinkSobolev A m) →L[ℝ] LinkSobolev A (m+2),
      ∀ q f, has_jacobi_value A 0 hm q f → lowerLinkSobolevCLM A (show m ≤ m+2 by omega) (K (q,f)) = q := by
  obtain ⟨shift,_,R,_,_,_,hSym,_,hR⟩ := exists_compact_shiftedJacobi_resolvent A hs
  obtain ⟨S,hS⟩ := exists_shifted_resolvent_lift A hs m shift R hR
  let X := LinkSobolev A m
  let L := lowerLinkSobolevCLM A (Nat.zero_le m)
  let J := simonWeakNegativeJacobi A hs hm
  let F : X × X →L[ℝ] X := shift • ContinuousLinearMap.fst ℝ X X + ContinuousLinearMap.snd ℝ X X
  have hinv (q : X) : R (shift • L q + J q) = L q := by
    refine (denseRange_smoothLinkSobolev A hs m).induction_on q
      (p := fun q => R (shift • L q + J q) = L q)
      (isClosed_eq (R.continuous.comp ((L.continuous.const_smul shift).add J.continuous)) L.continuous) ?_
    intro u
    simp only [L,J,lowerLinkSobolevCLM_smoothLinkSobolev,simonWeakNegativeJacobi_smooth]
    exact resolves_smooth_image A hs shift R hSym hR u
  refine ⟨S.comp F,fun q f hf => ?_⟩
  have he : L f = J q :=
    jacobi_pair_image_unique A hs (by decide : 2 ≤ 2)
      ((has_jacobi_value_iff_lower_orders A 0 hm q f).mp hf)
      ((exists_unshifted_linkJacobiCLM A hs 0).choose_spec.choose_spec.2.1 (lowerLinkSobolevCLM A hm q))
  apply lowerLinkSobolevCLM_injective A hs (Nat.zero_le m)
  rw [show lowerLinkSobolevCLM A (Nat.zero_le m)
        (lowerLinkSobolevCLM A (show m ≤ m+2 by omega) (S.comp F (q,f))) =
      lowerLinkSobolevCLM A (Nat.zero_le (m+2)) (S (F (q,f))) by
        apply Subtype.ext
        simp only [lowerLinkSobolevCLM_val,lowerLinkJet_lowerLinkSobolevCLM,ContinuousLinearMap.comp_apply],
    hS]
  change R (L (shift • q + f)) = L q
  rw [map_add,map_smul,he,hinv]

end
end Schauder.Analyticity
