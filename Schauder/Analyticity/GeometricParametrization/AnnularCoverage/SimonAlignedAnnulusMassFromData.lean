import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusRegular
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonStationaryVagueConvergence

/-! # The aligned annular mass budget from the Simon data -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}

/-- At each fixed Simon spine center the actual enlarged regular comparison
annulus has a near-unit upper mass budget through every sufficiently small
positive blow-up scale. -/
theorem SimonData.exists_aligned_annularCore_mass_lt
    {M : VarifoldMeasure (d + n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hk : k = l + 1) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {y : Vec n} (hy : y ∈ ball 0 (2 * τ))
    {η : ℝ} (hη : 0 < η) :
    let p := (splitCoords d n).symm (Φ y, y)
    let L := fderiv ℝ Φ y
    let K := simonComparisonAnnularCore L (chart.height (b y)).val
    ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z : Vec d × Vec n, simonAlignedToAmbient L z ∈ cthickening δ K →
        ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ((weight (blowup (k + n) M p ρ)).map (simonAmbientToAligned L)).real (simonAlignedBall z t) <
          (1 + η) * (volume : Measure (Vec (k + n))).real (ball 0 1) * t ^ (k + n) :=
  hS.exists_aligned_annularCore_mass_lt_of_full_vague_limit hM hsphere hy
    (simonComparisonAnnularCore_subset_regularSet_cylinderAt hk hsphere y)
    (hS.tendsto_integral_blowup_cylinderAt hM hy) hη

end Schauder.Analyticity
