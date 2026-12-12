import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusSupportMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphNearbyMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonUniformAnnulusRank

/-! # Coverage with an interior margin at a fixed Simon spine point -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- At a fixed Simon spine center, the controlled graph contains all support
points a fixed distance inside the solid at sufficiently small positive scales.
The excess threshold is common, while the scale threshold may depend on the center. -/
theorem NormalizedLinkChart.exists_excess_threshold_eventually_annularInterior_covered
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) (hk : k = l+1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {σ τ ε : ℝ},
      0 < σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τ K ε bounds → IsMultiplicityOneStationary (k+n) M →
      ∀ y ∈ ball (0 : Vec n) τ,
        let p := (splitCoords d n).symm (Φ y,y)
        let L := fderiv ℝ Φ y
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y),
          ∀ x ∈ (weight M).support,
            let w := simonAmbientToAligned L (x-p)
            3*ρ/4 < ‖w.1‖ → ‖w.1‖ < 3*ρ/2 → ‖w.2‖ < ρ →
            w ∈ (fun q => ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val)
              raw.height q) '' witnessParameterRegion Γ n 3 := by
  obtain ⟨ε₀, hε₀, hRank⟩ := chart.exists_excess_threshold_controlledAnnulus_fullRank (n := n) hs K hK bounds
  refine ⟨ε₀,hε₀,?_⟩
  intro M Φ b σ τ ε hσ hτ hτ₁ hε hsmall hData hM y hy p L
  obtain ⟨t₀,ht₀,hMass⟩ := hData.eventually_annularSolid_support_ball_mass_lt hM hσ hk hs hy
    (show 0 < (1/2 : ℝ) ^ (k+n) by positivity)
  let t := min t₀ (1/8)
  have ht : 0 < t := lt_min ht₀ (by norm_num)
  have ht₈ : t ≤ 1/8 := min_le_right _ _
  have hNear := hData.eventually_near_controlledAnnularGraph hM hσ hs hy (half_pos ht)
  filter_upwards [hNear,hMass,Ioo_mem_nhdsGT (show 0 < τ/16 by positivity)]
    with ρ hNearρ hMassρ hρ raw x hx w hLow hHigh hAx
  let c : SimonAnnularCenter n τ := ⟨(ρ,y),⟨hρ,hy⟩⟩
  let Θ := linkDirection (chart.height (b y)).val
  let F (q : UnitAnnulusPhysicalBase Γ n) := ρ • rescaledSimonGraph Θ raw.height q
  let align (z : Vec (d+n)) := simonAmbientToAligned L (z-p)
  have hAlign (z : Vec (d+n)) : align z =
      inverseSpineRotation L (splitCoords d n z - (Φ y,y)) := by
    simp only [align, simonAmbientToAligned, map_sub, p, ContinuousLinearEquiv.apply_symm_apply]
  have hInv (z : Vec (d+n)) : p + simonAlignedToAmbient L (align z) = z := by
    simp only [align, simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
      ContinuousLinearEquiv.symm_apply_apply]
    abel
  obtain ⟨q,hq,hqSolid,hDist⟩ := hNearρ raw x hx hLow hHigh hAx
  change F q ∈ annularSolid ρ at hqSolid
  let z := p + simonAlignedToAmbient L (F q)
  have hqDomain : q ∈ raw.domain := raw.annulus.mem_of_unit_bounds hq.1.1 hq.1.2 hq.2.le
  obtain ⟨_,⟨z',hz',rfl⟩,hImage⟩ := raw.annulus.image_subset ⟨q,hqDomain,rfl⟩
  have hImage' : align z' = F q := (hAlign z').trans hImage
  have hz : z ∈ (weight M).support := by
    change p + simonAlignedToAmbient L (F q) ∈ (weight M).support
    rwa [← hImage', hInv]
  have hZAlign : align z = F q := by
    change align (p + simonAlignedToAmbient L (F q)) = F q
    rw [← hImage',hInv]
  have hxSolid : w ∈ annularSolid ρ := by
    exact ⟨by linarith only [hLow,hρ.1],by linarith only [hHigh,hρ.1],by linarith only [hAx,hρ.1]⟩
  have hBall : ball x (ρ/4) ⊆ align ⁻¹' annularSolid ρ :=
    ball_subset_alignedAnnularSolid_of_interior L p hρ.1 le_rfl
      ⟨by linarith only [hLow], by linarith only [hHigh], hAx⟩
  have hW : align z ∈ (F '' witnessParameterRegion Γ n 3) ∩ annularSolid ρ :=
    hZAlign.symm ▸ ⟨⟨q,hq,rfl⟩,hqSolid⟩
  have hDist' : dist z x ≤ (ρ*t)/2 := by
    change dist x z < (t/2)*ρ at hDist
    rw [dist_comm]
    exact hDist.le.trans_eq (by ring)
  obtain ⟨hHeight,hFullRank⟩ := hRank hσ.le hτ hτ₁ hε hsmall hData c raw
  have hR : ρ*t < ρ/4 := by
    rw [show ρ/4 = ρ * (1/4) by ring]
    exact mul_lt_mul_of_pos_left (ht₈.trans_lt (by norm_num)) hρ.1
  have hW' : inverseSpineRotation L (splitCoords d n z - (Φ y,y)) ∈
      (F '' witnessParameterRegion Γ n 3) ∩ annularSolid ρ := by
    rwa [← hAlign]
  have hBall' : ball x (ρ/4) ⊆
      (fun Z => inverseSpineRotation L (splitCoords d n Z - (Φ y,y))) ⁻¹' annularSolid ρ := by
    intro Z hZ
    change inverseSpineRotation L (splitCoords d n Z - (Φ y,y)) ∈ annularSolid ρ
    rw [← hAlign]
    exact hBall hZ
  have hCover := raw.mem_controlledImage_of_near_unit_mass hM hk hρ.1 hs
    (hHeight.trans (by norm_num)) hFullRank
    hx hz hW' (mul_pos hρ.1 ht) hR hBall' hDist' (hMassρ x hx hxSolid t ht (min_le_left _ _))
  change inverseSpineRotation L (splitCoords d n x - (Φ y,y)) ∈
    (F '' witnessParameterRegion Γ n 3) ∩ annularSolid ρ at hCover
  rw [← hAlign] at hCover
  exact hCover.1

end Schauder.Analyticity
