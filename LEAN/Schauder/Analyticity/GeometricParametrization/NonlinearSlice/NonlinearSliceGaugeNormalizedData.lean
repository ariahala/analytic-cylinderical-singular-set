import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointContinuous
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelInverse
import Schauder.Geometry.Link.Spectral.LinkTranslationIsolatedVertex

/-! # Physical data for normalized comparison on an annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- The interior annulus in radius and spine coordinates for the second moment solve. -/
def unitAnnulusNormalizedBase (n : ℕ) : Set (Point n) :=
  Ioo (3/4) (3/2) ×ˢ ball 0 (1/2)

/-- Physical normal values and the normalized Hölder estimate at the two moment
zeros, for every smaller ball satisfying the quantitative first-order inputs. -/
def HasUnitAnnulusNormalizedComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a) (N : ℕ) (Cg Ch : ℝ) : Prop :=
    let B := ↥(linkDegreeOneSubspace A k)
    let X := Vec d × B
    let I := unitAnnulusGaugeBaseTrialIso B d n
    let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
    let S := unitAnnulusNormalizedBase n
    let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
    let model (r : ℝ) := unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) r) htr
      ((by norm_num : 0 < (3/4:ℝ)).trans_le (le_max_left _ _))
    ∃ f₀ f₁ : Point n × X → C(Γ,Vec d),
      (∀ p, I p ∈ unitAnnulusGaugeInterior P.threshold → ∀ θ : Γ,
        f₀ p θ = unitAnnulusRootNormalAt F.root 0 (I p) θ ∧
        f₁ p θ = unitAnnulusRootNormalAt F.root 1 (I p) θ) ∧
      ∀ {R γ : ℝ}, 0 < R → R ≤ P.threshold/2 → 0 ≤ γ → γ ≤ 1 →
      (∀ e ∈ S, ‖(model e.1).symm (J (f₀ (e,0)))‖ ≤ R/16 ∧
        ‖(model e.1).symm (J (f₁ (e,0)))‖ ≤ R/16) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        let err (f : Point n × X → C(Γ,Vec d)) := (model e.1).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => J (f (e,x))) z) - ContinuousLinearMap.id ℝ X
        ‖err f₀‖ ≤ 1/16 ∧ ‖err f₁‖ ≤ 1/16) →
      ∃ g₀ g₁ : Point n → X, ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
      (∀ e ∈ S, g₀ e ∈ ball (0:X) R ∧ J (f₀ (e,g₀ e))=0 ∧
        g₁ e ∈ ball (0:X) R ∧ J (f₁ (e,g₁ e))=0) ∧
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        (J (f₀ (e,z))=0 → z=g₀ e) ∧ (J (f₁ (e,z))=0 → z=g₁ e)) ∧
      HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (Cg*a) ∧
      HorizontalHolderBound S (fun e => f₁ (e,g₁ e)-f₀ (e,g₀ e)) N γ (Ch*a) ∧
      ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ N+1 →
        ‖iteratedFDeriv ℝ j g₀ e‖ ≤ Cg ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ Cg

end

end Schauder.Analyticity
