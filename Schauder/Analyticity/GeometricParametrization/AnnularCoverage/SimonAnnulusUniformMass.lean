import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonBlowupBallScaling
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelOpenMassLower
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelUniformTubeMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonOriginComparisonNear
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonUniformAnnularCoverage

/-! # The uniform annular covering input in Lemma 2.7 and Corollary 2.8 -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- After one surface-dependent shrink, a near-unit upper mass budget
holds at support points throughout the aligned solid and uniformly in
its spine center and scale. -/
theorem SimonData.exists_uniform_annularSolid_support_ball_mass_lt
    {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (h : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k+n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r₀ t₀ : ℝ), 0 < r₀ ∧ 0 < t₀ ∧ ∀ y ∈ ball (0 : Vec n) r₀,
      ∀ ρ ∈ Ioo (0 : ℝ) r₀, ∀ x ∈ (weight M).support,
        simonAmbientToAligned (fderiv ℝ Φ y) (x - (splitCoords d n).symm (Φ y,y)) ∈ annularSolid ρ →
        ∀ t : ℝ, 0 < t → t ≤ t₀ → (weight M).real (ball x (ρ*t)) <
          (1+η)*(volume : Measure (Vec (k+n))).real (ball 0 1)*(ρ*t)^(k+n) := by
  have hk₀ : 0 < k := by omega
  obtain ⟨δ,t₀,r₁,hδ,ht₀,hr₁,hMass⟩ := h.exists_uniform_tube_mass_lt_of_open_lower hM hτ hs
    (isCompact_simonOriginComparisonCore A.compact_link hs) simonOriginComparisonCore_subset_ball
    (fun _ hx => h.hasAreaDensity_one_on_originComparisonCore hk hs hx)
    (fun E hE hEball a ha => by
      obtain ⟨r,hr,hBound⟩ := h.exists_modelOpenSet_mass_lower hM hσ hτ hk₀ hs hE hEball ha
      exact ⟨r,hr,fun y hy ρ hρ => hBound y hy ρ hρ.1 hρ.2⟩) hη
  obtain ⟨r₂,hr₂,hNear⟩ := h.exists_near_originComparisonCore hM hσ hτ hs hδ
  let r := min (r₁/8) r₂
  refine ⟨r,8*t₀,lt_min (by positivity) hr₂,by positivity,?_⟩
  intro y hy ρ hρ x hx hSolid t ht htle
  have hy₂ : y ∈ ball 0 r₂ := ball_subset_ball (min_le_right _ _) hy
  have hy₁ : y ∈ ball 0 r₁ :=
    ball_subset_ball ((min_le_left _ _).trans (by linarith only [hr₁])) hy
  have hρ₂ : ρ < r₂ := hρ.2.trans_le (min_le_right _ _)
  have hρ₁ : 8*ρ ∈ Ioo (0 : ℝ) r₁ :=
    ⟨mul_pos (by norm_num) hρ.1,
      by have he := hρ.2.trans_le (min_le_left _ _ : r ≤ r₁/8); linarith only [he]⟩
  let p := (splitCoords d n).symm (Φ y,y)
  let X := (8*ρ)⁻¹ • (x-p)
  obtain ⟨z,hz,hXZ⟩ := hNear y hy₂ ρ hρ.1 hρ₂ x hx hSolid
  have hTube : X ∈ cthickening δ (simonOriginComparisonCore Γ n) :=
    mem_cthickening_of_dist_le X z δ _ hz hXZ.le
  have hBound := hMass y hy₁ (8*ρ) hρ₁ X hTube (t/8) (by positivity)
    (by linarith only [htle])
  exact weight_real_ball_lt_of_blowup_eight_ball_lt (k+n) M p x hρ.1 hBound

/-- Under the supplied Simon conclusions and stationarity, the selected
controlled annuli cover their entire solid on one smaller spine ball. The
excess threshold is common to the class, and the final radius can depend
on the surface. -/
theorem NormalizedLinkChart.exists_excess_threshold_hasCoveredSimonAnnuli
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) (hk : k = l+1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {σ τ ε : ℝ},
      0 < σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τ K ε bounds → IsMultiplicityOneStationary (k+n) M →
      ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
        SimonData chart M Φ b σ τ' K ε bounds ∧ HasCoveredSimonAnnuli chart M Φ b bounds σ τ' ε := by
  obtain ⟨e,he,hCover⟩ := chart.exists_excess_threshold_hasCoveredSimonAnnuli_of_uniform_mass (n := n)
    hs hk K hK bounds
  refine ⟨e,he,?_⟩
  intro M Φ b σ τ ε hσ hτ hτ₁ hε hSmall hData hM
  exact hCover hσ hτ hτ₁ hε hSmall hData hM
    (hData.exists_uniform_annularSolid_support_ball_mass_lt hM hσ hτ hk hs
      (show 0 < (1/2 : ℝ) ^ (k+n) by positivity))

end Schauder.Analyticity
