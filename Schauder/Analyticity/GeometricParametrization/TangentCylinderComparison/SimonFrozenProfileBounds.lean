import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessMixedAnnularSobolev
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceUntiltedProfile

/-! # The absolute and Hölder bounds for the four frozen fields -/

namespace Schauder.Analyticity

open Set Metric

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
variable {σ τ R η : ℝ}

theorem IsFrozenSimonProfile.eq_untilted
    {y : Vec n} {q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)} {χ : SmoothNormalSection A}
    (hq : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    (hL : fderiv ℝ Φ y = 0) (hb : (chart.height (b y)).val = v (b y).val)
    (htrial : ((0 : Vec d),(b y).val) ∈ ball 0 R) (hη : 0 < η) :
    (q.center,q.label) = (0,(b y).val) ∧ q.normal = 0 := by
  let z := PhysicalAngularSlice.untilted Γ (b y).val
  have hmodel := PhysicalAngularSlice.untilted_isNormalized (A := A) (n := n) hsphere k
    (fun x : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v x.1) x.2)
    (fun x : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v x.1) x.2) (b y).val
  obtain ⟨ht,hn⟩ := hq.2.2.2.2 z htrial (by rwa [hL,hb]) (PhysicalAngularSlice.untilted_near _ hη)
  exact ⟨ht.symm,hn.symm⟩

/-- The four terms of the frozen-field estimate at Sobolev order s+2, measured
both in supremum norm and by increments at the Simon Hölder exponent. -/
def FrozenSimonHolderEstimate (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ)
    {τ : ℝ} (Φ : Vec n → Vec d)
    (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k))
    (χ : ball (0 : Vec n) τ → SmoothNormalSection A) (σ M : ℝ) : Prop :=
  (∀ y, ‖smoothLinkSobolev A hsphere (s+2) (χ y)‖ + ‖(q y).center‖ + ‖fderiv ℝ Φ y.val‖ +
    ‖(q y).label‖ ≤ M) ∧
  ∀ y z, ‖smoothLinkSobolev A hsphere (s+2) (χ y) - smoothLinkSobolev A hsphere (s+2) (χ z)‖ +
    ‖(q y).center-(q z).center‖ + ‖fderiv ℝ Φ y.val-fderiv ℝ Φ z.val‖ + ‖(q y).label-(q z).label‖ ≤
    M * dist y.val z.val ^ σ

set_option cleanup.letToHave false in
/-- Relative estimates for the angular, translation and link components give the
full inhomogeneous Hölder bound: Simon supplies the tilt estimate, and all four
fields vanish at the untilted reference cone. -/
theorem frozenSimonHolderEstimate_of_increments {M : VarifoldMeasure (d+n)} {ε K : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hs : SimonData chart M Φ b σ τ K ε bounds)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hag : SimonLinkFamilyAgreement chart U v b τ)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hR : 0 < R) (hη : 0 < η)
    (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k))
    (χ : ball (0 : Vec n) τ → SmoothNormalSection A)
    (hq : ∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y))
    (s : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hinc : ∀ y z,
      ‖smoothLinkSobolev A hsphere (s+2) (χ y) - smoothLinkSobolev A hsphere (s+2) (χ z)‖ +
        ‖(q y).center-(q z).center‖ + ‖(q y).label-(q z).label‖ ≤ H*ε*dist y.val z.val ^ σ) :
    FrozenSimonHolderEstimate A hsphere k s Φ q χ σ ((H+K)*ε) := by
  let z₀ : ball (0 : Vec n) τ := ⟨0,mem_ball_self hτ⟩
  have hdouble : ball (0 : Vec n) τ ⊆ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ])
  have htrial : ((0 : Vec d),(b 0).val) ∈ ball 0 R := by
    rw [hs.link_zero]
    exact mem_ball_self hR
  obtain ⟨hgz,hnz⟩ := (hq z₀).eq_untilted hs.tilt_zero (hag.height_eq 0 (hdouble z₀.property)) htrial hη
  have ha₀ : (q z₀).center = 0 := congrArg Prod.fst hgz
  have hb₀ : (q z₀).label = 0 := (congrArg Prod.snd hgz).trans hs.link_zero
  have hχ₀ : smoothLinkSobolev A hsphere (s+2) (χ z₀) = 0 := by
    have hzero (θ : Γ) : ((χ z₀).val θ).val = 0 := by rw [(hq z₀).2.2.2.1 θ,hnz]; rfl
    have h := smoothLinkSobolev_linear_combination A hsphere (s+2) (χ z₀) (χ z₀) (χ z₀) 0 0
      (fun θ => by simp only [zero_smul,zero_add]; exact Subtype.ext (hzero θ))
    simpa only [zero_smul,zero_add] using h
  have hfull (y z : ball (0 : Vec n) τ) := hs.parameters_holder y.val (hdouble y.property)
    z.val (hdouble z.property)
  have hsum (y z : ball (0 : Vec n) τ) :
      ‖smoothLinkSobolev A hsphere (s+2) (χ y) - smoothLinkSobolev A hsphere (s+2) (χ z)‖ +
      ‖(q y).center-(q z).center‖ + ‖fderiv ℝ Φ y.val-fderiv ℝ Φ z.val‖ + ‖(q y).label-(q z).label‖ ≤
      ((H+K)*ε)*dist y.val z.val ^ σ := by
    have ht := (norm_fst_le ((fderiv ℝ Φ y.val,(b y.val).val)-(fderiv ℝ Φ z.val,(b z.val).val))).trans (hfull y z)
    change ‖fderiv ℝ Φ y.val-fderiv ℝ Φ z.val‖ ≤ _ at ht
    linarith only [hinc y z,ht]
  refine ⟨?_,hsum⟩
  intro y
  have h := hsum y z₀
  have hD : dist y.val z₀.val ^ σ ≤ 1 :=
    Real.rpow_le_one (dist_nonneg) ((mem_ball.mp y.property).le.trans hτ₁) hσ
  have h' := h.trans (mul_le_of_le_one_right (mul_nonneg (add_nonneg hH hK) hε) hD)
  simpa only [z₀,ha₀,hb₀,hχ₀,hs.tilt_zero,sub_zero] using h'

end Schauder.Analyticity
