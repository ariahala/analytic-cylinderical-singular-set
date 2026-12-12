import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields

/-! # The weighted base jets of the two normalized Simon slices -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
/-- On a ball of radius `1/8` about the unit radius, the normalized horizontal
witness and its tilted tangent cylinder differ by at most `C * ε * ρ ^ σ`
in the weighted jets of the divided height, link label and translation.
The height takes values in the continuous angular sections with their uniform
norm. A single pair of physical moment-normalized slices realizes all orders
and exponents, with the comparison constant fixed before the Simon data. -/
theorem SimonData.exists_weightedNormalizedSliceComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let S := unitAnnulusNormalizedBase n
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
        let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          ∃ (g₀ g₁ : Point n → Vec d × B) (v₀ v₁ : Point n → C(Γ, Vec d)),
            ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
            ContDiffOn ℝ ∞ v₀ S ∧ ContDiffOn ℝ ∞ v₁ S ∧
            (∀ e ∈ S, g₀ e ∈ ball 0 R ∧ g₁ e ∈ ball 0 R ∧
              ∃ q₀ q₁ : PhysicalAngularSlice Γ B,
                (q₀.center, q₀.label) = g₀ e ∧ (q₁.center, q₁.label) = g₁ e ∧
                q₀.normal = v₀ e ∧ q₁.normal = v₁ e ∧
                q₀.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L θ) e.1 e.2 ∧
                q₁.IsNormalized A hsphere k Θ T h e.1 e.2) ∧
            ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
              WeightedNormalizedSliceBounds g₀ g₁ v₀ v₁ α (C * (ε * ρ ^ σ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  obtain ⟨U, v, hU, h0, hv, R, hR, Cg, Ch, hC, ε₀, hε₀, hData⟩ :=
    SimonData.exists_normalizedSliceComparison chart n hsphere hk hl hcone hint K hK bound
  obtain ⟨C, hC₀, hWeighted⟩ :=
    exists_weightedNormalizedSliceBounds (E := C(Γ, Vec d)) (B := B) n d
      (Cg 2) (Ch 2) (hC 2).1 (hC 2).2
  refine ⟨U, v, hU, h0, hv, R, hR, C, hC₀, ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hAgreement, hWitness⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hAgreement, ?_⟩
  intro y hy ρ hρ hρτ
  obtain ⟨h, hPatch, g₀, g₁, v₀, v₁, hg₀, hg₁, hv₀, hv₁, hGeom, hJets⟩ :=
    hWitness y hy ρ hρ hρτ
  refine ⟨h, hPatch, g₀, g₁, v₀, v₁, hg₀, hg₁, hv₀, hv₁, hGeom, ?_⟩
  intro α hα hα₁
  obtain ⟨hG, hV, _⟩ := hJets 2 α hα hα₁
  exact hWeighted hα hα₁ (mul_nonneg hε (Real.rpow_nonneg hρ.le _))
    hg₀ hg₁ hv₀ hv₁ hG hV

end Schauder.Analyticity
