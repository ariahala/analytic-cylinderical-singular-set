import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusFixedCenterCoverage
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonDataRestrict
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessGluedAnnularEstimates

/-! # Uniform annular coverage on a smaller spine ball -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A bound at one common relative radius suffices to obtain controlled
coverage and the same Simon data after restricting the spine ball. -/
theorem NormalizedLinkChart.exists_excess_threshold_hasCoveredSimonAnnuli_of_uniform_mass
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) (hk : k = l+1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {σ τ ε : ℝ},
      0 < σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τ K ε bounds → IsMultiplicityOneStationary (k+n) M →
      (∃ (r₀ t₀ : ℝ), 0 < r₀ ∧ 0 < t₀ ∧ ∀ y ∈ ball (0 : Vec n) r₀,
        ∀ ρ ∈ Ioo (0 : ℝ) r₀, ∀ x ∈ (weight M).support,
          simonAmbientToAligned (fderiv ℝ Φ y) (x - (splitCoords d n).symm (Φ y,y)) ∈ annularSolid ρ →
          ∀ t : ℝ, 0 < t → t ≤ t₀ → (weight M).real (ball x (ρ*t)) <
            (1+(1/2 : ℝ)^(k+n))*(volume : Measure (Vec (k+n))).real (ball 0 1)*(ρ*t)^(k+n)) →
      ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
        SimonData chart M Φ b σ τ' K ε bounds ∧ HasCoveredSimonAnnuli chart M Φ b bounds σ τ' ε := by
  obtain ⟨εr,hεr,hRank⟩ := chart.exists_excess_threshold_controlledAnnulus_fullRank (n := n) hs K hK bounds
  obtain ⟨εs,hεs,hRotation⟩ := exists_simonHorizontalInputThreshold (k := k) d n K hK bounds
    (r := 1) (s := 1/32) (by norm_num) (by norm_num)
  let e := (1/16 : ℝ)/K
  have he : 0 < e := div_pos (by norm_num) hK
  refine ⟨min (min εr εs) e,lt_min (lt_min hεr hεs) he,?_⟩
  intro M Φ b σ τ ε hσ hτ hτ₁ hε hsmall hData hM hUniform
  obtain ⟨r₀,t₀,hr₀,ht₀,hMass⟩ := hUniform
  have hSlope : K*ε ≤ 1/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hsmall.trans (min_le_right _ _))
  let t := min t₀ (1/64)
  have ht : 0 < t := lt_min ht₀ (by norm_num)
  have hEvent := hData.eventually_uniform_near_controlledAnnularGraph_of_mem_solid hM hσ hτ hs (half_pos ht)
  obtain ⟨r,hr,hNear⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hEvent
  let τ' := min (τ/2048) (min r₀ r)
  have hτ' : 0 < τ' := lt_min (by positivity) (lt_min hr₀ hr)
  have hτ's : τ' < τ/1024 := (min_le_left _ _).trans_lt (by linarith only [hτ])
  have hτ'τ : τ' ≤ τ := hτ's.le.trans (by linarith only [hτ])
  refine ⟨τ',⟨hτ',hτ's⟩,hData.restrict_radius hτ' hτ'τ (hSlope.trans (by norm_num)),?_⟩
  intro c
  rcases c with ⟨⟨ρ,y⟩,⟨hρ,hy⟩⟩
  have hρ' : ρ < τ/16 := hρ.2.trans_le (by linarith only [hτ'τ])
  have hyLarge : y ∈ ball 0 τ := ball_subset_ball hτ'τ hy
  let cLarge : SimonAnnularCenter n τ := ⟨(ρ,y),⟨⟨hρ.1,hρ'⟩,hyLarge⟩⟩
  obtain ⟨raw⟩ := hData.nonempty_annularGraph (c := (ρ,y)) hyLarge hρ.1 hρ'
  refine ⟨raw,?_⟩
  obtain ⟨hHeight,hFullRank⟩ := hRank hσ.le hτ hτ₁ hε
    ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)) hData cLarge raw
  have hRot := (hRotation chart M Φ b σ τ ε hσ.le hτ hτ₁ hε
    ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)) hData y hyLarge ρ hρ.1 hρ').2.1
  have hρSmall : ρ < τ' := hρ.2.trans (by linarith only [hτ'])
  have hρr : ρ ∈ Ioo (0 : ℝ) r :=
    ⟨hρ.1,hρSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hρ₀ : ρ ∈ Ioo (0 : ℝ) r₀ :=
    ⟨hρ.1,hρSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hy₀ : y ∈ ball 0 r₀ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
  exact raw.coversSolid_of_near_graph_and_mass hData hM hτ hSlope
    (ball_subset_ball hτ's.le hy) hρ.1 (hρSmall.trans hτ's) hRot hk hs hHeight hFullRank ht
    (min_le_right _ _) (hNear hρr y hyLarge raw)
    (fun x hx hSolid => hMass y hy₀ ρ hρ₀ x hx hSolid t ht (min_le_left _ _))

end Schauder.Analyticity
