import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! # Cancellation of the first variation of the signed high source -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped InnerProductSpace Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

open private jet_addScaledSection negativeJacobi_addScaledSection
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
open private testHeightL2_contDiff translationOp_clm_comp
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen
open private simonNegativeLinkJacobi_zeroSection_ambient
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation

private theorem simonScaledHighJacobi_smul (u : SimonCompactJacobiTest A hs k K)
    (t : ℝ) (p : Point n) :
    simonScaledHighJacobi A hs k
      (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t) p =
      t • simonScaledHighJacobi A hs k u.height p := by
  let Z := SimonCompactJacobiTest.zeroSection A
  let H := fun q => (smoothLinkSobolev A hs 0 (u.height q)).val
  have hZ : (smoothLinkSobolev A hs 0 Z).val = 0 := by
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs Z (0 : C(Γ, Vec d)) (fun _ => rfl), map_zero]
  have hJZ : (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs Z)).val = 0 := by
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs _ (0 : C(Γ, Vec d))
      (fun θ => (simonNegativeLinkJacobi_zeroSection_ambient A hs θ).symm), map_zero]
  have hH : (fun q => (smoothLinkSobolev A hs 0 (simonTestHeightCombination A Z (u.height q) t)).val) =
      t • H := by
    funext q
    simp only [simonTestHeightCombination, jet_addScaledSection, hZ, zero_add, Pi.smul_apply, H]
  have hJ : (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs
      (simonTestHeightCombination A Z (u.height p) t))).val =
      t • (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val := by
    simp only [simonTestHeightCombination, negativeJacobi_addScaledSection, jet_addScaledSection,
      hJZ, zero_add]
  have hlin : translationOp k (t • H) p = t • translationOp k H p :=
    congrFun (translationOp_clm_comp (k := k) (t • ContinuousLinearMap.id ℝ (LinkJetL2 A 0))
      H (testHeightL2_contDiff A hs u 2)) p
  change p.1 • (translationOp k _ p - (p.1 ^ 2)⁻¹ • _) = _
  rw [hH, hJ, hlin, smul_comm ((p.1 ^ 2)⁻¹), ← smul_sub, smul_comm p.1]
  rfl

/-- At the reference cylinder the signed high source has zero first derivative
against each smooth high test, along every smooth compactly supported trial
variation. The trial is independent of the stationarity equation. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_highSourceTested_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l + 1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A)
    (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η))
    (p : Point n) (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R) :
    HasDerivAt (fun t : ℝ => simonHighSourceTested A hs D v hkl (t • u.translation) (t • u.label)
      (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t)
      p η) 0 0 := by
  have h := (hg.hasDerivAt_scaledPhysicalBalances hU h₀ hv hmin hk hkl R hK hKR D u 0 0 η hη p hp).2.2
  let c := ⟪simonScaledHighJacobi A hs k u.height p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ
  change HasDerivAt _ c 0 at h
  have hmodel : HasDerivAt (fun t : ℝ => t * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hfield (t : ℝ) : simonJacobiFixedField A ∘
      (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t) =
      t • u.field := by
    funext q
    apply ContinuousMap.ext
    intro θ
    change (0 : Vec d) + t • ((u.height q).val θ).val = t • ((u.height q).val θ).val
    rw [zero_add]
  unfold simonHighSourceTested simonHighEulerTested
  simp_rw [simonScaledHighJacobi_smul u, real_inner_smul_left, hfield]
  simpa only [Pi.sub_apply, sub_self] using! (hmodel.sub h)

/-- Any differentiable geometric high representative of the signed source
along a compact trial variation has zero derivative at the model. -/
theorem HasSimonGaugeModelGeometry.highSource_derivative_eq_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l + 1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n)
    (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R)
    {F : ℝ → simonHighL2Space A k} {X : simonHighL2Space A k} (hF : HasDerivAt F X 0)
    (hpair : ∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      ∀ᶠ t : ℝ in 𝓝 0, ⟪(F t).val, (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
        simonHighSourceTested A hs D v hkl (t • u.translation) (t • u.label)
          (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t)
          p η) : X = 0 := by
  apply Subtype.ext
  apply eq_zero_of_simonHighPairings (hs := hs) X.property
  intro η hη
  have hval : HasDerivAt (fun t => (F t).val) X.val 0 :=
    (simonHighL2Space A k).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hF
  have hinner : HasDerivAt (fun t => ⟪(F t).val, (smoothLinkSobolev A hs 0 η).val⟫_ℝ)
      ⟪X.val, (smoothLinkSobolev A hs 0 η).val⟫_ℝ 0 := by
    simpa only [inner_zero_right, zero_add] using hval.inner ℝ (hasDerivAt_const _ _)
  have hzero := hg.hasDerivAt_highSourceTested_zero hU h₀ hv hmin hk hkl R hK hKR D u η hη p hp
  exact hinner.unique (hzero.congr_of_eventuallyEq (hpair η hη))

/-- A differentiable angular Sobolev lift of the signed high source has zero
derivative at the model whenever its value jet realizes the high test pairings. -/
theorem HasSimonGaugeModelGeometry.highSourceSobolev_derivative_eq_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l + 1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n)
    (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R)
    {s : ℕ} {F : ℝ → LinkSobolev A s} {X : LinkSobolev A s} (hF : HasDerivAt F X 0)
    (hhigh : ∀ᶠ t : ℝ in 𝓝 0, lowerLinkJet A (Nat.zero_le s) (F t) ∈ simonHighL2Space A k)
    (hpair : ∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      ∀ᶠ t : ℝ in 𝓝 0, ⟪lowerLinkJet A (Nat.zero_le s) (F t), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
        simonHighSourceTested A hs D v hkl (t • u.translation) (t • u.label)
          (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t)
          p η) : X = 0 := by
  let V := simonHighL2Space A k
  let _ : CompleteSpace V := (show IsClosed (V : Set (LinkJetL2 A 0)) from
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).inter
      (simonModelLowSpace A k).isClosed_orthogonal).completeSpace_coe
  let lower := (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
  have hlower (z : LinkSobolev A s) : lower z = lowerLinkJet A (Nat.zero_le s) z :=
    lowerLinkSobolevCLM_val A (Nat.zero_le s) z
  let P := V.orthogonalProjectionOnto.comp lower
  have hfix : (fun t => (P (F t)).val) =ᶠ[𝓝 0] lower ∘ F := hhigh.mono fun t ht => by
    change V.starProjection (lower (F t)) = lower (F t)
    exact V.starProjection_eq_self_iff.mpr ((hlower (F t)).symm ▸ ht)
  have hPF : HasDerivAt (P ∘ F) (P X) 0 := P.hasFDerivAt.comp_hasDerivAt 0 hF
  have hPX := hg.highSource_derivative_eq_zero hU h₀ hv hmin hk hkl R hK hKR D u p hp hPF
    (fun η hη => (hfix.and (hpair η hη)).mono fun t ⟨hl, he⟩ => by
      change (P (F t)).val = lower (F t) at hl
      exact (congrArg (fun w : LinkJetL2 A 0 => ⟪w, (smoothLinkSobolev A hs 0 η).val⟫_ℝ)
        (hl.trans (hlower (F t)))).trans he)
  have hzero : HasDerivAt (fun t => (P (F t)).val) 0 0 := by
    have hcomp : HasDerivAt (fun t => (P (F t)).val) (V.subtypeL (P X)) 0 :=
      V.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hPF
    rwa [hPX, map_zero] at hcomp
  have hX : lower X = 0 := (lower.hasFDerivAt.comp_hasDerivAt 0 hF).unique
    (hzero.congr_of_eventuallyEq hfix.symm)
  apply lowerLinkSobolevCLM_injective A hs (Nat.zero_le s)
  rw [map_zero]
  exact Subtype.ext hX

end
end Schauder.Analyticity
