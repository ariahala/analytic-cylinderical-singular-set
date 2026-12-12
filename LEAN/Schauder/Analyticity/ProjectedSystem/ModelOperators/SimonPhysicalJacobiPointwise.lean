import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiAmplitudeTests
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiAmplitudeVariation
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiWeakDerivative

/-! # Pointwise derivatives of the three physical balances on the positive cylinder -/

namespace Schauder.Analyticity
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
set_option cleanup.letToHave false

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The physical divergence minus the source, paired with fixed translation,
label and angular directions. The zero column of the area covector is the
source and its remaining columns are the radial and spine fluxes. -/
def simonPhysicalTestedBalance (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d)) (p : Point n) : ℝ :=
  let C := simonPhysicalAmplitudeCoefficient A D v hk a b H w β η
  (∑ j, dirDeriv (coordDir n j) (C j.succ) p) - C 0 p

omit [CompactSpace Γ] in
private theorem pointwise_of_tested_actions
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hkl : k=l+1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    {V : Set (Point n)} (hV : IsOpen V) (hr : ∀ p ∈ V, 0 < p.1)
    (M : Point n → ℝ) (hM : ContinuousOn M V)
    (hw : ∀ (φ : Point n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V
        (s • u.translation) (fun p => φ p • w) (s • u.label) (fun p => φ p • β)
        (s • u.field) (fun p => φ p • η)) (-(∫ p in V, φ p * M p)) 0) :
    ∀ p ∈ V, HasDerivAt (fun s : ℝ => simonPhysicalTestedBalance A D v hkl
      (s • u.translation) (s • u.label) (s • u.field) w β η p) (M p) 0 := by
  let C c (s : ℝ) (p : Point n) := simonPhysicalAmplitudeCoefficient A D v hkl
    (s • u.translation) (s • u.label) (s • u.field) w β η c p
  have hC c p (hp : p ∈ V) : ContDiffAt ℝ 2 (C c).uncurry (0,p) :=
    (hg.contDiffAt_simonPhysicalAmplitudeCoefficient hU h₀ hv hkl D u w β η hη c p (hr p hp)).of_le (by simp)
  apply hasDerivAt_div_sub_source_of_compactTestActions hV (fun j => C j.succ) (C 0) M
    (fun j => hC j.succ) (hC 0) hM
  intro φ hφ hc hφV
  apply (hw φ hφ hc hφV).congr_of_eventuallyEq
  exact (hg.eventually_simonPhysicalWeakAreaVariation_eq_amplitudeCoefficients hU h₀ hv hkl D u w β η hη
    φ (hφ.of_le (by simp)) hc hV.measurableSet hφV hr).mono fun _ h => h.symm

private theorem zero_amplitude {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Point n → ℝ) :
    (fun p => φ p • (0 : E)) = 0 := funext fun p => smul_zero (φ p)

/-- Pointwise linearization of the three scaled physical balances. The
translation component is paired in the metric of the normal translations;
the high identity holds against every smooth complementary normal section.
The only test restrictions are smoothness, high membership and a common
compact support for the background fields in the positive cylinder. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_scaledPhysicalBalances
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (w : Vec d) (β : linkDegreeOneSubspace A k)
    (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η))
    (p : Point n) (hp : p ∈ Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R) :
    let B (s : ℝ) := simonPhysicalTestedBalance A D v hkl
      (s • u.translation) (s • u.label) (s • u.field)
    let H := fun q => (smoothLinkSobolev A hs 0 (u.height q)).val
    let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
    (HasDerivAt (fun s => B s w 0 0 p / p.1^(k-2))
      ⟪simonTranslationGramOperator A hs (p.1 • translationOp k u.translation p),w⟫_ℝ 0) ∧
    (HasDerivAt (fun s => B s 0 β 0 p / p.1^(k-1)) ⟪p.1^2 • degreeOneOp k u.label p,β⟫_ℝ 0) ∧
    HasDerivAt (fun s => B s 0 0 (simonJacobiFixedField A η) p / p.1^(k-2))
      ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J),(smoothLinkSobolev A hs 0 η).val⟫_ℝ 0 := by
  let V := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hr (q) (hq : q ∈ V) : 0 < q.1 := hq.1.1
  have hd := continuousOn_simonJacobiModelDensities u w β η hr
  have htest := hg.hasDerivAt_physicalJacobiAmplitudeTests hU h₀ hv hmin hk hkl R hK hKR D u w β η hη
  have hz : ∀ i, ContDiffOn ℝ ∞ (fun x => (0 : C(Γ,Vec d)) (A.param i x)) (A.param i).source :=
    fun _ => contDiffOn_const
  have hη' : ∀ i, ContDiffOn ℝ ∞ (fun x => simonJacobiFixedField A η (A.param i x)) (A.param i).source :=
    fun i => contDiffOn_infty.mpr (η.property i)
  refine ⟨hasDerivAt_unweight_radialBalance hp.1.1 (k-2) ?_,
    hasDerivAt_unweight_radialBalance hp.1.1 (k-1) ?_,hasDerivAt_unweight_radialBalance hp.1.1 (k-2) ?_⟩
  · apply pointwise_of_tested_actions hg hU h₀ hv hkl D u w 0 0 hz hV hr (simonTranslationModelDensity u w) hd.1 _ p hp
    intro φ hφ hc hsupp
    simpa only [zero_amplitude] using (htest φ hφ hc hsupp).1
  · apply pointwise_of_tested_actions hg hU h₀ hv hkl D u 0 β 0 hz hV hr (simonLabelModelDensity u β) hd.2.1 _ p hp
    intro φ hφ hc hsupp
    simpa only [zero_amplitude] using (htest φ hφ hc hsupp).2.1
  · apply pointwise_of_tested_actions hg hU h₀ hv hkl D u 0 0 (simonJacobiFixedField A η) hη' hV hr (simonHighModelDensity u η) hd.2.2 _ p hp
    intro φ hφ hc hsupp
    simpa only [zero_amplitude] using (htest φ hφ hc hsupp).2.2

end
end Schauder.Analyticity
