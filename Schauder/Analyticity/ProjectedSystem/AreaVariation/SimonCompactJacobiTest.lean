import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactTestDisplacement
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalModeJacobiPairing

/-! # Smooth compactly supported tests for the three cylinder modes -/

namespace Schauder.Analyticity
open Set
open scoped ContDiff
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1}

/-- The test data of the area lemma. The complementary field is a smooth
normal section at each base point whose angular representative is jointly
smooth in each link chart. All three supports lie in the compact base set. -/
structure SimonCompactJacobiTest (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (K : Set (Point n)) where
  translation : Point n → Vec d
  label : Point n → linkDegreeOneSubspace A k
  height : Point n → SmoothNormalSection A
  smoothTranslation : ContDiff ℝ ∞ translation
  smoothLabel : ContDiff ℝ ∞ label
  smoothHeight : ∀ i, ContDiffOn ℝ ∞
    (fun z : Point n × Vec l => ((height z.1).val (A.param i z.2)).val) (univ ×ˢ (A.param i).source)
  high : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (height p))
  translationSupport : tsupport translation ⊆ K
  labelSupport : tsupport label ⊆ K
  heightSupport : ∀ p ∉ K, ∀ θ, ((height p).val θ).val = 0

namespace SimonCompactJacobiTest
variable {K : Set (Point n)}

/-- The height as a continuous angular field with its true pointwise values. -/
def field (u : SimonCompactJacobiTest A hs k K) (p : Point n) : C(Γ,Vec d) := by
  letI := A.chartedSpace
  exact ⟨_,(SmoothNormalSection.contMDiff_ambient A (u.height p)).continuous⟩

omit [CompactSpace Γ] in
theorem field_support (u : SimonCompactJacobiTest A hs k K) (hK : IsClosed K) : tsupport u.field ⊆ K :=
  closure_minimal (fun p hp => by
    by_contra hn
    exact hp (ContinuousMap.ext (u.heightSupport p hn))) hK

theorem contDiff_field (u : SimonCompactJacobiTest A hs k K) : ContDiff ℝ 1 u.field :=
  contDiff_one_of_simonTestHeight_chart u.field u.smoothHeight

theorem differentiable_angularL2 (u : SimonCompactJacobiTest A hs k K) :
    Differentiable ℝ (fun p => (smoothLinkSobolev A hs 0 (u.height p)).val) := by
  have he : (fun p => (smoothLinkSobolev A hs 0 (u.height p)).val) = (linkContinuousJetL A) ∘ u.field :=
    funext fun p => (linkContinuousJetL_eq_smoothLinkSobolev A hs _ _ (fun _ => rfl)).symm
  rw [he]; exact (linkContinuousJetL A).differentiable.comp (u.contDiff_field.differentiable one_ne_zero)

/-- Both diagonal tests in polarization stay in the manuscript's test class. -/
def addScaled (u w : SimonCompactJacobiTest A hs k K) (c : ℝ) (hc : IsClosed K) :
    SimonCompactJacobiTest A hs k K where
  translation := u.translation + c • w.translation
  label := u.label + c • w.label
  height p := simonTestHeightCombination A (u.height p) (w.height p) c
  smoothTranslation := u.smoothTranslation.add (w.smoothTranslation.const_smul c)
  smoothLabel := u.smoothLabel.add (w.smoothLabel.const_smul c)
  smoothHeight i := (u.smoothHeight i).add ((w.smoothHeight i).const_smul c)
  high p := simonTestHeightCombination_high A hs _ _ c (u.high p) (w.high p)
  translationSupport := closure_minimal (fun p hp => by
    by_contra hn
    exact hp (by simp [image_eq_zero_of_notMem_tsupport (fun h => hn (u.translationSupport h)),
      image_eq_zero_of_notMem_tsupport (fun h => hn (w.translationSupport h))])) hc
  labelSupport := closure_minimal (fun p hp => by
    by_contra hn
    exact hp (by simp [image_eq_zero_of_notMem_tsupport (fun h => hn (u.labelSupport h)),
      image_eq_zero_of_notMem_tsupport (fun h => hn (w.labelSupport h))])) hc
  heightSupport p hp θ := by
    change ((u.height p).val θ).val + c • ((w.height p).val θ).val = 0
    simp [u.heightSupport p hp θ,w.heightSupport p hp θ]

omit [CompactSpace Γ] in
theorem field_addScaled (u w : SimonCompactJacobiTest A hs k K) (c : ℝ) (hc : IsClosed K) :
    (u.addScaled w c hc).field = u.field + c • w.field := rfl

end SimonCompactJacobiTest
end
end Schauder.Analyticity
