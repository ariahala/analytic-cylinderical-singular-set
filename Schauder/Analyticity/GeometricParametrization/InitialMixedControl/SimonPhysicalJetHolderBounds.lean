import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceInitialHolderLocalization
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.PhysicalFrozenGaugeJet
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenProfileBounds
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily

/-! # Joint Hölder control of the physical weighted jets -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

/-- Local estimates centered throughout the Simon domain give the joint Hölder norm
on the square cylinder of radius τ/16. The reference field only needs to be defined
on the spine ball where the tangent cylinders were chosen. -/
theorem cylHolder_le_on_simonBase {E : Type*} [NormedAddCommGroup E] {τ σ M B : ℝ} {α : ℝ≥0}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (F : Point n → E) (f : ball (0 : Vec n) τ → E)
    (hb : ∀ y, ‖f y‖ ≤ B) (hi : ∀ y z, ‖f y - f z‖ ≤ B * dist y.val z.val ^ σ)
    (hlocal : ∀ c : SimonAnnularCenter n τ,
      physicalAnnularHolderNorm c.val.2 c.val.1 α (fun p => F p - f c.spine) ≤ ENNReal.ofReal (M*c.val.1 ^ σ)) :
    cylHolder α (τ/16) F ≤ ENNReal.ofReal (18*M+3*B) := by
  classical
  let f' (y : Vec n) := if h : y ∈ ball (0 : Vec n) τ then f ⟨y,h⟩ else 0
  have hsub : ball (0 : Vec n) (τ/16) ⊆ ball 0 τ := ball_subset_ball (by linarith only [hτ])
  apply cylHolder_le_of_physicalAnnularHolderNorm (f := f') (σ := σ)
    (by linarith only [hτ₁,hτ]) hασ hσ₁ hM hB
  · intro y hy
    simpa only [f',dite_eq_left (hsub hy)] using hb ⟨y,hsub hy⟩
  · intro y hy z hz
    simpa only [f',dite_eq_left (hsub hy),dite_eq_left (hsub hz)] using hi ⟨y,hsub hy⟩ ⟨z,hsub hz⟩
  · intro c hc
    simpa only [f',dite_eq_left (hsub hc.2),SimonAnnularCenter.spine] using
      hlocal ⟨c,hc.1,hsub hc.2⟩

private theorem norm_frozenAngularSobolevJet_le (n : ℕ) {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    (s j : ℕ) (χ : SmoothNormalSection A) {H : ℝ} (hH : 0 ≤ H)
    (h : j = 0 → ‖smoothLinkSobolev A hsphere (s+2) χ‖ ≤ H) :
    ‖frozenAngularSobolevJet n A hsphere (s+2-j) χ j‖ ≤ H := by
  cases j with
  | zero => simpa only [frozenAngularSobolevJet,ContinuousMultilinearMap.norm_constOfIsEmpty,Nat.sub_zero] using h rfl
  | succ j =>
    change ‖(0 : Point n [×(j+1)]→L[ℝ] LinkSobolev A (s+2-(j+1)))‖ ≤ H
    rw [ContinuousMultilinearMap.opNorm_zero]
    exact hH

private theorem norm_frozenAngularSobolevJet_sub_le (n : ℕ) {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    (s j : ℕ) (χ χ' : SmoothNormalSection A) {H : ℝ} (hH : 0 ≤ H)
    (h : j = 0 → ‖smoothLinkSobolev A hsphere (s+2) χ - smoothLinkSobolev A hsphere (s+2) χ'‖ ≤ H) :
    ‖frozenAngularSobolevJet n A hsphere (s+2-j) χ j - frozenAngularSobolevJet n A hsphere (s+2-j) χ' j‖ ≤ H := by
  cases j with
  | zero =>
    let z := smoothLinkSobolev A hsphere (s+2) χ - smoothLinkSobolev A hsphere (s+2) χ'
    have he : frozenAngularSobolevJet n A hsphere (s+2) χ 0 - frozenAngularSobolevJet n A hsphere (s+2) χ' 0 =
        ContinuousMultilinearMap.constOfIsEmpty ℝ _ z := by apply ContinuousMultilinearMap.ext; intro w; rfl
    rw [Nat.sub_zero,he,ContinuousMultilinearMap.norm_constOfIsEmpty]
    exact h rfl
  | succ j =>
    change ‖(0 : Point n [×(j+1)]→L[ℝ] LinkSobolev A (s+2-(j+1))) - 0‖ ≤ H
    rw [sub_zero,ContinuousMultilinearMap.opNorm_zero]
    exact hH

set_option cleanup.letToHave false in
/-- The three physical angular jets in orders s+2, s+1 and s satisfy a joint
unweighted Hölder estimate right down to radius zero. -/
theorem cylHolder_physicalAngularSobolevJet_le {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {τ σ M H : ℝ} {α : ℝ≥0} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (s j : ℕ) (hj : j ≤ 2)
    {Φ : Vec n → Vec d} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hq : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ H)
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (Q : Point n → C(Γ,Vec d))
    (hs : ∀ c : SimonAnnularCenter n τ, ∀ p ∈ physicalAnnularBaseBall c.val, ∀ θ : Γ,
      ContDiffAt ℝ ∞ (fun x => Q x θ) p)
    (hlocal : ∀ c : SimonAnnularCenter n τ, PhysicalAnnularAngularSobolevBound A hsphere s Q
      (q c.spine).normal c.val.2 c.val.1 (M*c.val.1^σ)) :
    cylHolder α (τ/16) (physicalAngularSobolevJet A hsphere (s+2-j) j Q) ≤ ENNReal.ofReal (18*M+3*H) := by
  apply cylHolder_le_on_simonBase hτ hτ₁ hασ hσ₁ hM hH _
    (fun y => frozenAngularSobolevJet n A hsphere (s+2-j) (χ y) j)
  · intro y
    apply norm_frozenAngularSobolevJet_le _ _ _ _ hH
    intro _
    have h := hq.1 y
    linarith only [h,norm_nonneg (q y).center,norm_nonneg (fderiv ℝ Φ y.val),norm_nonneg (q y).label]
  · intro y z
    apply norm_frozenAngularSobolevJet_sub_le _ _ _ _ _ (mul_nonneg hH (Real.rpow_nonneg dist_nonneg _))
    intro _
    have h := hq.2 y z
    linarith only [h,norm_nonneg ((q y).center-(q z).center),norm_nonneg (fderiv ℝ Φ y.val-fderiv ℝ Φ z.val),
      norm_nonneg ((q y).label-(q z).label)]
  · intro c
    exact (((hlocal c).canonical (χ c.spine) (hχ c.spine) (hs c) j hj).2 α α.coe_nonneg
      (hασ.trans hσ₁)).1

end Schauder.Analyticity
