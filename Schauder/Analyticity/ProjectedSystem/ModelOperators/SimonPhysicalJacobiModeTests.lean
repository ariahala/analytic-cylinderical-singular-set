import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiCurrents

/-! # Testing the linearized physical balance in each individual mode -/

namespace Schauder.Analyticity
open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

namespace SimonCompactJacobiTest

private def zeroHeight (A : LinkAtlas l Γ) : SmoothNormalSection A :=
  ⟨fun _ => 0,fun _ _ => contDiffOn_const⟩

private theorem zeroHeight_jet : (smoothLinkSobolev A hs 0 (zeroHeight A)).val = 0 := by
  rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs (zeroHeight A) (0 : C(Γ,Vec d)) (fun _ => rfl),map_zero]

private def zeroTest : SimonCompactJacobiTest A hs k K where
  translation := 0
  label := 0
  height _ := zeroHeight A
  smoothTranslation := contDiff_const
  smoothLabel := contDiff_const
  smoothHeight _ := contDiffOn_const
  high _ := by
    simp only [is_high_link_section,lowerLinkJet_smoothLinkSobolev,zeroHeight_jet,
      simonModel_high_iff_orthogonal,Submodule.zero_mem]
  translationSupport := by simp
  labelSupport := by simp
  heightSupport _ _ _ := rfl

/-- Retain only the translation, label or high component of a test. -/
private def translationTest (w : SimonCompactJacobiTest A hs k K) : SimonCompactJacobiTest A hs k K :=
  { zeroTest with
    translation := w.translation
    smoothTranslation := w.smoothTranslation
    translationSupport := w.translationSupport }

private def labelTest (w : SimonCompactJacobiTest A hs k K) : SimonCompactJacobiTest A hs k K :=
  { zeroTest with label := w.label, smoothLabel := w.smoothLabel, labelSupport := w.labelSupport }

private def highTest (w : SimonCompactJacobiTest A hs k K) : SimonCompactJacobiTest A hs k K :=
  { w with
    translation := 0
    smoothTranslation := contDiff_const
    translationSupport := by simp
    label := 0
    smoothLabel := contDiff_const
    labelSupport := by simp }

private theorem pzero (u : SimonCompactJacobiTest A hs k K) (p : Point n) :
    simonHighJacobiPairing A hs k u.height (fun _ => zeroHeight A) p = 0 := by
  simp [simonHighJacobiPairing,simonTestGradientPairing,zeroHeight_jet,dirDeriv]

end SimonCompactJacobiTest

open SimonCompactJacobiTest

/-- The derivatives of the translation, degree-one and complementary physical
weak balances give their respective model currents, with the physical powers
of the radius and the unscaled angular Jacobi operator. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_physicalJacobiModeTests
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u w : SimonCompactJacobiTest A hs k K) :
    let B := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v B (s • u.translation) w.translation
      (s • u.label) 0 (s • u.field) 0)
      (∫ p in B, simonTranslationJacobiPairing A hs k u.translation w.translation p) 0) ∧
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v B (s • u.translation) 0
      (s • u.label) w.label (s • u.field) 0)
      (∫ p in B, p.1^(k+1) * simonTestGradientPairing u.label w.label p) 0) ∧
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v B (s • u.translation) 0
      (s • u.label) 0 (s • u.field) w.field)
      (∫ p in B, simonHighJacobiPairing A hs k u.height w.height p) 0 := by
  intro B
  have t := hg.hasDerivAt_threePhysicalJacobiCurrents hU h₀ hv hmin hk hkl R hK hKR D u (translationTest w)
  have b := hg.hasDerivAt_threePhysicalJacobiCurrents hU h₀ hv hmin hk hkl R hK hKR D u (labelTest w)
  have h := hg.hasDerivAt_threePhysicalJacobiCurrents hU h₀ hv hmin hk hkl R hK hKR D u (highTest w)
  have ht (p : Point n) : simonThreeJacobiCurrents u (translationTest w) p =
      simonTranslationJacobiPairing A hs k u.translation w.translation p := by
    change simonTranslationJacobiPairing A hs k u.translation w.translation p +
      p.1^(k+1)*simonTestGradientPairing u.label 0 p +
      simonHighJacobiPairing A hs k u.height (fun _ => zeroHeight A) p = _
    simp [pzero,simonTestGradientPairing,dirDeriv]
  have hb (p : Point n) : simonThreeJacobiCurrents u (labelTest w) p =
      p.1^(k+1)*simonTestGradientPairing u.label w.label p := by
    change simonTranslationJacobiPairing A hs k u.translation 0 p +
      p.1^(k+1)*simonTestGradientPairing u.label w.label p +
      simonHighJacobiPairing A hs k u.height (fun _ => zeroHeight A) p = _
    simp [pzero,simonTranslationJacobiPairing,dirDeriv]
  have hh (p : Point n) : simonThreeJacobiCurrents u (highTest w) p =
      simonHighJacobiPairing A hs k u.height w.height p := by
    change simonTranslationJacobiPairing A hs k u.translation 0 p +
      p.1^(k+1)*simonTestGradientPairing u.label 0 p + simonHighJacobiPairing A hs k u.height w.height p = _
    simp [simonTranslationJacobiPairing,simonTestGradientPairing,dirDeriv]
  simp only [ht] at t
  simp only [hb] at b
  simp only [hh] at h
  exact ⟨t,b,h⟩

end
end Schauder.Analyticity
