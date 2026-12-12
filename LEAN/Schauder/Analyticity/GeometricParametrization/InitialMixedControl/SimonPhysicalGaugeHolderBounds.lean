import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonPhysicalJetHolderBounds

/-! # Joint Hölder control of the center and the link label of the solved slice -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

private theorem norm_frozenCenterJet_le (L : Vec n →L[ℝ] Vec d) (a : Vec d) (j : ℕ) :
    ‖frozenCenterJet L a j‖ ≤ ‖L‖ + ‖a‖ := by
  cases j with
  | zero => simpa only [frozenCenterJet,LinearIsometryEquiv.norm_map] using norm_frozenCenterDerivative_le L a
  | succ j => simpa only [frozenCenterJet,norm_zero] using add_nonneg (norm_nonneg L) (norm_nonneg a)

private theorem norm_frozenCenterJet_sub_le (L L' : Vec n →L[ℝ] Vec d) (a a' : Vec d) (j : ℕ) :
    ‖frozenCenterJet L a j - frozenCenterJet L' a' j‖ ≤ ‖L-L'‖ + ‖a-a'‖ := by
  cases j with
  | zero => simpa only [frozenCenterJet,← map_sub,LinearIsometryEquiv.norm_map] using
      norm_frozenCenterDerivative_sub_le L L' a a'
  | succ j => simpa only [frozenCenterJet,sub_self,norm_zero] using add_nonneg (norm_nonneg (L-L')) (norm_nonneg (a-a'))

private theorem norm_frozenLabelJet_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (b : B) (j : ℕ) : ‖frozenLabelJet n b j‖ ≤ ‖b‖ := by
  cases j with
  | zero => simp [frozenLabelJet]
  | succ j => simpa only [frozenLabelJet,norm_zero] using norm_nonneg b

private theorem norm_frozenLabelJet_sub_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (b b' : B) (j : ℕ) : ‖frozenLabelJet n b j - frozenLabelJet n b' j‖ ≤ ‖b-b'‖ := by
  cases j with
  | zero =>
    have he : frozenLabelJet n b 0 - frozenLabelJet n b' 0 = ContinuousMultilinearMap.constOfIsEmpty ℝ _ (b-b') := by
      apply ContinuousMultilinearMap.ext; intro m; rfl
    rw [he,ContinuousMultilinearMap.norm_constOfIsEmpty]
  | succ j => simpa only [frozenLabelJet,sub_self,norm_zero] using norm_nonneg (b-b')

set_option cleanup.letToHave false in
/-- Global estimates for DA, r D²A, B, r DB and r² D²B on the square cylinder. -/
theorem cylHolder_physicalGaugeJets_le {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {τ σ M H : ℝ} {α : ℝ≥0} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (s : ℕ)
    {Φ : Vec n → Vec d} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hq : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ H)
    (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (hs : ∀ c : SimonAnnularCenter n τ, ContDiffOn ℝ ∞ G (physicalAnnularBaseBall c.val))
    (hlocal : ∀ c : SimonAnnularCenter n τ, PhysicalAnnularGaugeBounds c.val G (Φ c.val.2) (fderiv ℝ Φ c.val.2)
      (q c.spine).center (q c.spine).label α (M*c.val.1^σ)) :
    (∀ j ≤ 1, cylHolder α (τ/16) (fun p : Point n => p.1^j • iteratedFDeriv ℝ (j+1) (fun x => (G x).1) p) ≤
      ENNReal.ofReal (18*M+3*H)) ∧
    ∀ j ≤ 2, cylHolder α (τ/16) (fun p : Point n => p.1^j • iteratedFDeriv ℝ j (fun x => (G x).2) p) ≤
      ENNReal.ofReal (18*M+3*H) := by
  constructor
  · intro j hj
    apply cylHolder_le_on_simonBase hτ hτ₁ hασ hσ₁ hM hH _
      (fun y => frozenCenterJet (fderiv ℝ Φ y.val) (q y).center j)
    · intro y
      apply (norm_frozenCenterJet_le _ _ _).trans
      linarith only [hq.1 y,norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ y)),norm_nonneg (q y).label]
    · intro y z
      apply (norm_frozenCenterJet_sub_le _ _ _ _ _).trans
      linarith only [hq.2 y z,norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ y) -
        smoothLinkSobolev A hsphere (s+2) (χ z)),norm_nonneg ((q y).label-(q z).label)]
    · intro c
      exact ((hlocal c).sub_frozen (hs c)).1 j hj
  · intro j hj
    apply cylHolder_le_on_simonBase hτ hτ₁ hασ hσ₁ hM hH _ (fun y => frozenLabelJet n (q y).label j)
    · intro y
      apply (norm_frozenLabelJet_le _ _ _).trans
      linarith only [hq.1 y,norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ y)),
        norm_nonneg (q y).center,norm_nonneg (fderiv ℝ Φ y.val)]
    · intro y z
      apply (norm_frozenLabelJet_sub_le _ _ _ _).trans
      linarith only [hq.2 y z,norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ y) -
        smoothLinkSobolev A hsphere (s+2) (χ z)),norm_nonneg ((q y).center-(q z).center),
        norm_nonneg (fderiv ℝ Φ y.val-fderiv ℝ Φ z.val)]
    · intro c
      exact ((hlocal c).sub_frozen (hs c)).2 j hj

end Schauder.Analyticity
