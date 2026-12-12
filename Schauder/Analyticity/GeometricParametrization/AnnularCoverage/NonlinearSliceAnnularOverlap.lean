import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedPair

/-! # Agreement of normalized slices in overlapping horizontal parametrizations -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

/-- The continuous normal field is realized by actual intersections in the specified
root ball. The horizontal radius and angle can differ from the prescribed ones. -/
def HasPhysicalAngularRoots
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (η : ℝ) (e : Point n)
    (g : Vec d × B) (v : C(Γ, Vec d)) : Prop :=
  ∀ θ : Γ, ∃ (s : ℝ) (ω : Γ),
    (s,ω,v θ) ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η ∧
    UnitAnnulusPhysicalIsRoot Θ T u g.1 g.2 (e.1,θ,e.2) (s,ω,v θ)

/-- A solved physical gauge, with its quantitative trial margin, small root
representatives, and uniqueness among normalized physical roots. The two
root radii record the smaller realization and the larger uniqueness domain. -/
structure IsSolvedPhysicalGaugeAt [CompactSpace Γ] (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (h : UnitAnnulusPhysicalBase Γ n → Vec d) (R η δ : ℝ) (e : Point n)
    (g : Vec d × ↥(linkDegreeOneSubspace A k)) (v : C(Γ, Vec d)) : Prop where
  trial_le : ‖g‖ ≤ R / 8
  moment_zero : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A v) = 0
  roots : HasPhysicalAngularRoots Θ T h η e g v
  unique : ∀ t ∈ closedBall 0 R, ∀ w : C(Γ, Vec d),
    HasPhysicalAngularRoots Θ T h δ e t w →
    unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A w) = 0 → t = g ∧ w = v

/-- Coincident horizontal image points give the same intersection in the
translated and dilated coordinates, even when their horizontal angles differ. -/
theorem UnitAnnulusPhysicalIsRoot.of_horizontalGraph_similarity
    {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {u₀ u₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a A₀ : Vec d} {b : B}
    {Y : Vec n} {c : ℝ} {e : Point n} {θ ω ω' : Γ} {s s' : ℝ} {v : Vec d}
    (hroot : UnitAnnulusPhysicalIsRoot Θ T u₀ a b (e.1,θ,e.2) (s,ω,v))
    (hlift : unitAnnulusHorizontalGraph u₁ (s',ω',Y + c • e.2) =
      (A₀,Y) + c • unitAnnulusHorizontalGraph u₀ (s,ω,e.2)) :
    UnitAnnulusPhysicalIsRoot Θ T u₁ (A₀ + c • a) b
      (c * e.1,θ,Y + c • e.2) (s',ω',c • v) := by
  refine ⟨(sphericalNormalFiber Γ θ).smul_mem _ hroot.1, sub_eq_zero.mpr ?_⟩
  have h₀ := sub_eq_zero.mp hroot.2
  change s • ω.val + u₀ (s,ω,e.2) = a + e.1 • Θ (b,θ) + T (b,θ) v at h₀
  have h₁ := congrArg Prod.fst hlift
  change s' • ω'.val + u₁ (s',ω',Y + c • e.2) =
    A₀ + c • (s • ω.val + u₀ (s,ω,e.2)) at h₁
  change s' • ω'.val + u₁ (s',ω',Y + c • e.2) =
    A₀ + c • a + (c * e.1) • Θ (b,θ) + T (b,θ) (c • v)
  rw [h₁,h₀,smul_add,smul_add,smul_smul,map_smul]
  abel

/-- A positive similarity identifies the center, label and normal of two
moment solves at a common physical base point. One-sided horizontal lifts of
the source intersections suffice. Their horizontal parameters may change. -/
theorem IsSolvedPhysicalGaugeAt.eq_of_horizontal_lifts [CompactSpace Γ]
    {A : LinkAtlas l Γ} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {k : ℕ}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {u₀ u₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {R₀ η₀ δ₀ R₁ η₁ δ₁ : ℝ}
    {e : Point n} {g₀ g₁ : Vec d × ↥(linkDegreeOneSubspace A k)} {v₀ v₁ : C(Γ, Vec d)}
    {A₀ : Vec d} {Y : Vec n} {c : ℝ} (hc : 0 < c)
    (h₀ : IsSolvedPhysicalGaugeAt A hsphere k Θ T u₀ R₀ η₀ δ₀ e g₀ v₀)
    (h₁ : IsSolvedPhysicalGaugeAt A hsphere k Θ T u₁ R₁ η₁ δ₁
      (c * e.1,Y + c • e.2) g₁ v₁)
    (htrial : (A₀ + c • g₀.1,g₀.2) ∈ closedBall (0 : Vec d × ↥(linkDegreeOneSubspace A k)) R₁)
    (hlift : ∀ (θ : Γ) (s : ℝ) (ω : Γ),
      (s,ω,v₀ θ) ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η₀ →
      UnitAnnulusPhysicalIsRoot Θ T u₀ g₀.1 g₀.2 (e.1,θ,e.2) (s,ω,v₀ θ) →
      ∃ (s' : ℝ) (ω' : Γ),
        (s',ω',c • v₀ θ) ∈ ball (unitAnnulusPhysicalModel (c * e.1,θ,Y + c • e.2)) δ₁ ∧
        unitAnnulusHorizontalGraph u₁ (s',ω',Y + c • e.2) =
          (A₀,Y) + c • unitAnnulusHorizontalGraph u₀ (s,ω,e.2)) :
    (A₀ + c • g₀.1,g₀.2) = g₁ ∧ c • v₀ = v₁ := by
  apply h₁.unique _ htrial
  · intro θ
    obtain ⟨s,ω,hs,hr⟩ := h₀.roots θ
    obtain ⟨s',ω',hs',hgraph⟩ := hlift θ s ω hs hr
    exact ⟨s',ω',hs',hr.of_horizontalGraph_similarity hgraph⟩
  · exact (unitAnnulusGaugeMoments_similarity_zero_iff A hsphere k hc.ne' v₀).2 h₀.moment_zero

end

end Schauder.Analyticity
