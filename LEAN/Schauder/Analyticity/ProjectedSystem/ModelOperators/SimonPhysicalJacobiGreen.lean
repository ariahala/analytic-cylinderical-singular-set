import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiTest
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelEnergy

/-! # Green identities for the three physical Jacobi currents -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

noncomputable section

variable {n k d l : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : Set (Vec d)} (A : LinkAtlas l Γ) [CompactSpace Γ] (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
  {K V : Set (Point n)}

private theorem translation_energy_green (hk : 2 ≤ k) (H W : Point n → E)
    (hH : ContDiff ℝ 2 H) (hW : ContDiff ℝ 1 W) (hc : HasCompactSupport W)
    (hWV : tsupport W ⊆ V) (hr : ∀ p ∈ V, 0 < p.1) :
    (∫ p in V, p.1^(k-1) * simonTestGradientPairing H W p) =
      -(∫ p in V, p.1^(k-1) * ⟪translationOp k H p,W p⟫_ℝ) := by
  have hcoef : ((k-2 : ℕ) : ℝ) + 1 = (k:ℝ)-1 := by rw [Nat.cast_sub hk]; norm_num; ring
  simpa only [show k-2+1 = k-1 by omega,degreeOneOp,hcoef,translationOp,simonTestGradientPairing] using
    degreeOne_energy_green (k-2) H W hH hW hc V hWV hr

private theorem dirDeriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] F) (a : Point n → E) (ha : Differentiable ℝ a) (u : Point n) :
    dirDeriv u (G ∘ a) = G ∘ dirDeriv u a := by
  funext p
  simp only [dirDeriv,G.fderiv_comp_left (ha p),ContinuousLinearMap.comp_apply,Function.comp_apply]

private theorem translationOp_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] F) (a : Point n → E) (ha : ContDiff ℝ 2 a) :
    translationOp k (G ∘ a) = G ∘ translationOp k a := by
  have hd u : ContDiff ℝ 1 (dirDeriv u a) := (ha.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h1 := dirDeriv_clm_comp G a (ha.differentiable (by norm_num))
  have h2 (u : Point n) := dirDeriv_clm_comp G (dirDeriv u a) ((hd u).differentiable one_ne_zero) u
  funext p
  simp only [translationOp,h1,h2,Function.comp_apply,map_add,map_smul,map_sum]

omit [CompactSpace Γ] in
/-- The translation pairing is the negative weak action of the scaled translation
operator, measured by the actual translation Gram form. -/
theorem simonTranslationJacobiPairing_green (hk : 2 ≤ k) (u w : SimonCompactJacobiTest A hs k K)
    (hK : IsCompact K) (hKV : K ⊆ V) (hV : MeasurableSet V) (hr : ∀ p ∈ V, 0 < p.1) :
    (∫ p in V, simonTranslationJacobiPairing A hs k u.translation w.translation p) =
      -(∫ p in V, p.1^(k-2) * ⟪simonTranslationGramOperator A hs (p.1 • translationOp k u.translation p),
        w.translation p⟫_ℝ) := by
  let G := simonTranslationGramOperator A hs
  have hu : ContDiff ℝ 2 u.translation := u.smoothTranslation.of_le (by simp)
  have hw : ContDiff ℝ 1 w.translation := w.smoothTranslation.of_le (by simp)
  have hc : HasCompactSupport w.translation := hK.of_isClosed_subset (isClosed_tsupport _) w.translationSupport
  have he := translation_energy_green hk (G ∘ u.translation) w.translation (G.contDiff.comp hu) hw hc
    (w.translationSupport.trans hKV) hr
  rw [translationOp_clm_comp G u.translation hu] at he
  simp only [simonTestGradientPairing,dirDeriv_clm_comp G u.translation (hu.differentiable (by norm_num)),
    Function.comp_apply] at he
  refine he.trans (congrArg Neg.neg (setIntegral_congr_fun hV fun p _ => ?_))
  rw [map_smul,real_inner_smul_left,← mul_assoc,← pow_succ,show k-2+1=k-1 by omega]

omit [CompactSpace Γ] in
/-- The label action is the scaled degree-one operator with radial drift
`(k+1)/r` and the negative Green sign. -/
theorem simonDegreeOneJacobiPairing_green (hk : 2 ≤ k) (u w : SimonCompactJacobiTest A hs k K)
    (hK : IsCompact K) (hKV : K ⊆ V) (hV : MeasurableSet V) (hr : ∀ p ∈ V, 0 < p.1) :
    (∫ p in V, p.1^(k+1) * simonTestGradientPairing u.label w.label p) =
      -(∫ p in V, p.1^(k-1) * ⟪p.1^2 • degreeOneOp k u.label p,w.label p⟫_ℝ) := by
  have hc : HasCompactSupport w.label := hK.of_isClosed_subset (isClosed_tsupport _) w.labelSupport
  have he := degreeOne_energy_green k u.label w.label (u.smoothLabel.of_le (by simp))
    (w.smoothLabel.of_le (by simp)) hc V (w.labelSupport.trans hKV) hr
  refine he.trans (congrArg Neg.neg (setIntegral_congr_fun hV fun p _ => ?_))
  change p.1^(k+1) * ⟪degreeOneOp k u.label p,w.label p⟫_ℝ =
    p.1^(k-1) * ⟪p.1^2 • degreeOneOp k u.label p,w.label p⟫_ℝ
  rw [real_inner_smul_left (degreeOneOp k u.label p) (w.label p) (p.1^2),← mul_assoc,← pow_add,show k-1+2=k+1 by omega]

private theorem testHeightL2_contDiff (u : SimonCompactJacobiTest A hs k K) (j : ℕ) :
    ContDiff ℝ j (fun p => (smoothLinkSobolev A hs 0 (u.height p)).val) := by
  have he : (fun p => (smoothLinkSobolev A hs 0 (u.height p)).val) = (linkContinuousJetL A) ∘ u.field :=
    funext fun p => (linkContinuousJetL_eq_smoothLinkSobolev A hs _ _ (fun _ => rfl)).symm
  rw [he]
  exact (linkContinuousJetL A).contDiff.comp (contDiff_of_simonTestHeight_chart j u.field u.smoothHeight)

omit [CompactSpace Γ] in
private theorem testHeightL2_support (w : SimonCompactJacobiTest A hs k K) (hK : IsClosed K) :
    tsupport (fun p => (smoothLinkSobolev A hs 0 (w.height p)).val) ⊆ K := by
  apply closure_minimal _ hK
  intro p hp
  by_contra hn
  apply hp
  exact (smoothLinkSobolev_zero_eq_zero_iff A hs (w.height p)).mpr (w.heightSupport p hn)

private theorem compactTest_integrableOn {F : Point n → ℝ} (hK : IsCompact K)
    (hF : ContinuousOn F K) (hz : ∀ p ∉ K, F p = 0) : IntegrableOn F V := by
  exact ((hF.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hz).restrict

/-- The high-mode weak action tests the scaled base Euler operator minus the
shifted angular Jacobi term in the angular Hilbert space. -/
theorem simonHighJacobiPairing_green (hk : 2 ≤ k) (u w : SimonCompactJacobiTest A hs k K)
    (hK : IsCompact K) (hKV : K ⊆ V) (hr : ∀ p ∈ V, 0 < p.1)
    (hpair : IntegrableOn (simonHighJacobiPairing A hs k u.height w.height) V) :
    let H := fun p => (smoothLinkSobolev A hs 0 (u.height p)).val
    let W := fun p => (smoothLinkSobolev A hs 0 (w.height p)).val
    let J := fun p => (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
    (∫ p in V, simonHighJacobiPairing A hs k u.height w.height p) =
      -(∫ p in V, p.1^(k-2) * ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J p),W p⟫_ℝ) := by
  intro H W J
  have hH : ContDiff ℝ 2 H := testHeightL2_contDiff A hs u 2
  have hW : ContDiff ℝ 1 W := testHeightL2_contDiff A hs w 1
  have hsW : tsupport W ⊆ K := testHeightL2_support A hs w hK.isClosed
  have hcW : HasCompactSupport W := hK.of_isClosed_subset (isClosed_tsupport W) hsW
  let g (p : Point n) := p.1^(k-1) * simonTestGradientPairing H W p
  let b (p : Point n) := p.1^(k-1) * ⟪translationOp k H p,W p⟫_ℝ
  let j (p : Point n) := p.1^(k-1) * ((p.1^2)⁻¹ * ⟪J p,W p⟫_ℝ)
  have hsep (p : Point n) : simonHighJacobiPairing A hs k u.height w.height p = g p + j p :=
    mul_add _ _ _
  have hG := translation_energy_green hk H W hH hW hcW (hsW.trans hKV) hr
  have hD (u : Point n) : ContDiff ℝ 1 (dirDeriv u H) := (hH.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDD (u : Point n) : Continuous (dirDeriv u (dirDeriv u H)) :=
    ((hD u).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgrad : IntegrableOn g V := by
    apply compactTest_integrableOn hK
    · apply (continuous_fst.pow _).continuousOn.mul
      change ContinuousOn (fun p => ∑ i, ⟪dirDeriv (coordDir n i) H p,dirDeriv (coordDir n i) W p⟫_ℝ) K
      apply Continuous.continuousOn
      apply continuous_finsetSum
      intro i _
      exact (hD (coordDir n i)).continuous.inner ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · intro p hp
      simp [g,simonTestGradientPairing,dirDeriv,fderiv_of_notMem_tsupport ℝ (fun hm => hp (hsW hm))]
  have hb : IntegrableOn b V := by
    apply compactTest_integrableOn hK
    · have hdrift : ContinuousOn (fun p : Point n => ((k:ℝ)-1)/p.1) K :=
        continuousOn_const.div continuous_fst.continuousOn (fun p hp => (hr p (hKV hp)).ne')
      have hop : ContinuousOn (translationOp k H) K :=
        (((hDD (radialDir n)).continuousOn.add (hdrift.smul (hD (radialDir n)).continuous.continuousOn))).add
          ((continuous_finsetSum _ fun i _ => hDD (tangentDir i)).continuousOn)
      exact (continuous_fst.pow _).continuousOn.mul (hop.inner hW.continuous.continuousOn)
    · intro p hp
      simp [b,image_eq_zero_of_notMem_tsupport (fun hm => hp (hsW hm))]
  have hj : IntegrableOn j V := by
    apply (hpair.sub hgrad).congr
    filter_upwards with p
    change simonHighJacobiPairing A hs k u.height w.height p - g p = j p
    rw [hsep]; abel
  have he (p : Point n) : p.1^(k-2) * ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J p),W p⟫_ℝ =
      b p - j p := by
    rw [real_inner_smul_left,← mul_assoc,← pow_succ,show k-2+1 = k-1 by omega,inner_sub_left,real_inner_smul_left,mul_sub]
  simp_rw [hsep,he]
  rw [integral_add hgrad hj,integral_sub hb hj]
  change (∫ p in V, g p) = -(∫ p in V, b p) at hG
  rw [hG]
  ring

end
end Schauder.Analyticity
