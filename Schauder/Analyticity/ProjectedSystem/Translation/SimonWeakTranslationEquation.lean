import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationCurrentTests
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalVariation

/-! # The weak translation equation of the realized stationary slice -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}



namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The physical, angularly integrated translation current is divergence-free
in the distributional sense on every open subset of the positive-radius base. -/
theorem weightedTranslationCurrent_weak (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (w : Vec d) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    (∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.weightedTranslationCurrent hk w j p) = 0 :=
  P.weightedTranslationCurrent_weak_of_chartVariations hk w hB
    (fun ψ hψ hψc hψs => E.translationVariations_integrable_sum_eq_zero hM hk p₀ hB hsub w ψ hψ hψc hψs)
    φ hφ hc hs

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
