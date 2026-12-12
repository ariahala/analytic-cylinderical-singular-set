import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceSolvedAngularChartJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGraphPolarNormalTransport

/-! # Identifying the actual solved unit slices of two tangent cylinders -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

/-- The moment normalization, trial margin and root margin of a tangent
cylinder at unit radius and zero axial coordinate. -/
structure PhysicalAngularSlice.IsSmallTangentGauge
    (q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k))
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (t : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)) (R η : ℝ) : Prop where
  normalized : q.IsNormalized A hsphere k (fun z => linkDirection (v z.1) z.2)
    (fun z => linkPolarNormalTransportAt (v z.1) z.2)
    (tangentHorizontalHeight t.1 (linkDirection (v t.2))) 1 (0 : Vec n)
  trial : (q.center,q.label) ∈ ball 0 R
  near : ∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
    ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η

/-- The normalized comparison of two cylinders supplies actual physical unit
slices, a uniform bound on their difference, and uniqueness at its first
endpoint among all candidates in the prescribed physical neighborhoods. -/
theorem IsNormalizedTangentAngularSlicePair.exists_smallTangentGauges
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    {t t' : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)}
    {C : AnnularChartCover A} {Cg Ch K : ℕ → ℝ} {R η a : ℝ}
    {g₀ g₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k)} {v₀ v₁ : Point n → C(Γ,Vec d)}
    (hpair : IsNormalizedTangentAngularSlicePair A hsphere k (fun z => linkDirection (v z.1) z.2)
      (fun z => linkPolarNormalTransportAt (v z.1) z.2) t.1 (linkDirection (v t.2))
      (tangentHorizontalHeight t'.1 (linkDirection (v t'.2))) a Cg Ch R η g₀ g₁ v₀ v₁)
    (hang : UnitSliceAngularJetComparison C (v₀ (1,0)) (v₁ (1,0)) K a)
    (q₁ : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k))
    (hg₁ : (q₁.center,q₁.label) = g₁ (1,0)) (hv₁ : q₁.normal = v₁ (1,0))
    (hn₁ : q₁.IsNormalized A hsphere k (fun z => linkDirection (v z.1) z.2)
      (fun z => linkPolarNormalTransportAt (v z.1) z.2)
      (tangentHorizontalHeight t'.1 (linkDirection (v t'.2))) 1 (0 : Vec n))
    (hnear₁ : ∀ θ, (q₁.horizontalRadius θ,q₁.horizontalAngle θ,q₁.normal θ) ∈
      ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η) :
    ∃ q₀ : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
      q₀.IsSmallTangentGauge hsphere v t R η ∧ q₁.IsSmallTangentGauge hsphere v t' R η ∧
      (∀ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        q.IsSmallTangentGauge hsphere v t R η →
          (q.center,q.label) = (q₀.center,q₀.label) ∧ q.normal = q₀.normal) ∧
      ‖(q₁.center,q₁.label)-(q₀.center,q₀.label)‖ ≤ Cg 0 * a ∧
      UnitSliceAngularJetComparison C q₀.normal q₁.normal K a := by
  let e : Point n := (1,0)
  have he : e ∈ unitAnnulusNormalizedBase n :=
    ⟨⟨by norm_num [e],by norm_num [e]⟩,mem_ball_self (by norm_num)⟩
  obtain ⟨q₀,hg₀,hv₀,hn₀,hnear₀,huniq⟩ := hpair.2.2
  have htr := hpair.1.2.2.2.2.1 e he
  refine ⟨q₀,⟨hn₀,hg₀ ▸ htr.1,hnear₀⟩,⟨hn₁,hg₁ ▸ htr.2.1,hnear₁⟩,?_,?_,?_⟩
  · intro q hq
    obtain ⟨hg,hv,_⟩ := huniq q hq.trial hq.normalized hq.near
    exact ⟨hg.trans hg₀.symm,hv.trans hv₀.symm⟩
  · rw [hg₁,hg₀]
    have h := (hpair.1.2.2.2.2.2 0 0 le_rfl zero_le_one).1.1 0 le_rfl e he
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using h
  · rwa [hv₀,hv₁]

end Schauder.Analyticity
