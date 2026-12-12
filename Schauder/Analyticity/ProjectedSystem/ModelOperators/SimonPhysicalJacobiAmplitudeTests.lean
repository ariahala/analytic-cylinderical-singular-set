import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiOperators
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiModelDensity

/-! # Physical Jacobi operators on arbitrary compact scalar amplitudes -/

namespace Schauder.Analyticity
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

private theorem field_ofAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (w : Vec d)
    (β : linkDegreeOneSubspace A k) (η : SmoothNormalSection A)
    (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) :
    (SimonCompactJacobiTest.ofAmplitude φ hφ w β η hη).field =
      fun p => φ p • simonJacobiFixedField A η := by
  funext p
  exact ContinuousMap.ext fun θ => SimonCompactJacobiTest.field_ofAmplitude_apply φ hφ w β η hη p θ

private theorem heightL2_ofAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (w : Vec d)
    (β : linkDegreeOneSubspace A k) (η : SmoothNormalSection A)
    (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) (p : Point n) :
    (smoothLinkSobolev A hs 0 ((SimonCompactJacobiTest.ofAmplitude φ hφ w β η hη).height p)).val =
      φ p • (smoothLinkSobolev A hs 0 η).val := by
  rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs _
    ((SimonCompactJacobiTest.ofAmplitude φ hφ w β η hη).field p) (fun _ => rfl),
    show (SimonCompactJacobiTest.ofAmplitude φ hφ w β η hη).field p = φ p • simonJacobiFixedField A η
      from congrFun (field_ofAmplitude φ hφ w β η hη) p,
    map_smul, linkContinuousJetL_eq_smoothLinkSobolev A hs η (simonJacobiFixedField A η) (fun _ => rfl)]

private theorem factor_amplitude {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r c : ℝ) (x y : E) : r * ⟪x,c • y⟫_ℝ = c * (r * ⟪x,y⟫_ℝ) := by
  rw [real_inner_smul_right x y c]
  ring

/-- Separate physical tests with arbitrary smooth compact scalar amplitude.
The background and the test may have different compact supports. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_physicalJacobiAmplitudeTests
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (a : Vec d) (b : linkDegreeOneSubspace A k)
    (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ioo 0 R ×ˢ ball 0 R) :
    let V := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) (fun p => φ p • a)
      (s • u.label) 0 (s • u.field) 0) (-(∫ p in V, φ p * simonTranslationModelDensity u a p)) 0) ∧
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) 0
      (s • u.label) (fun p => φ p • b) (s • u.field) 0) (-(∫ p in V, φ p * simonLabelModelDensity u b p)) 0) ∧
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) 0
      (s • u.label) 0 (s • u.field) (fun p => φ p • simonJacobiFixedField A η))
      (-(∫ p in V, φ p * simonHighModelDensity u η p)) 0 := by
  intro V
  let w := SimonCompactJacobiTest.ofAmplitude φ hφ a b η hη
  let u' := u.enlargeSupport (subset_union_left (s := K) (t := tsupport φ))
  let w' := w.enlargeSupport (subset_union_right (s := K) (t := tsupport φ))
  obtain ⟨ht,hb,hh⟩ := hg.hasDerivAt_physicalJacobiOperators hU h₀ hv hmin hk hkl R
    (hK.union hc) (union_subset hKR hsupp) D u' w'
  have hV : MeasurableSet V := measurableSet_Ioo.prod isOpen_ball.measurableSet
  refine ⟨ht.congr_deriv (congrArg Neg.neg (setIntegral_congr_fun hV fun p _ => ?_)),
    hb.congr_deriv (congrArg Neg.neg (setIntegral_congr_fun hV fun p _ => ?_)), ?_⟩
  · exact factor_amplitude (p.1^(k-2)) (φ p)
      (simonTranslationGramOperator A hs (p.1 • translationOp k u.translation p)) a
  · exact factor_amplitude (p.1^(k-1)) (φ p) (p.1^2 • degreeOneOp k u.label p) b
  · have hfield : w'.field = fun p => φ p • simonJacobiFixedField A η := field_ofAmplitude φ hφ a b η hη
    rw [hfield] at hh
    apply hh.congr_deriv
    apply congrArg Neg.neg
    apply setIntegral_congr_fun hV
    intro p _
    change _ * ⟪_,(smoothLinkSobolev A hs 0 (w.height p)).val⟫_ℝ = φ p * simonHighModelDensity u η p
    rw [heightL2_ofAmplitude φ hφ a b η hη p]
    exact factor_amplitude (p.1^(k-2)) (φ p) _ (smoothLinkSobolev A hs 0 η).val

end
end Schauder.Analyticity
