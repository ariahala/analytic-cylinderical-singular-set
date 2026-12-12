import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalCharts

/-! # The physical normal slice intersections of a horizontal Simon annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem exists_uniform_unitAnnulusSliceIntersection_for_linkFamily
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hv₀ : v 0 = 0)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source))
    (hT : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        linkPolarNormalTransportAt (v z.1) (A.param i z.2)) (U ×ˢ (A.param i).source))
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j (1 / 2) 2 1 ⊆ G j) :
    let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
    let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
    ∃ μ η : ℝ, 0 < μ ∧ 0 < η ∧ ball 0 μ ⊆ U ∧
      ∀ h : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h μ) →
        ∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
          ∀ (a : Vec d) (b : ↥(linkDegreeOneSubspace A k)), ‖a‖ < μ → ‖b‖ < μ →
            ∃! z : UnitAnnulusPhysicalRoot Γ,
              z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T h a b x z := by
  intro Θ T
  have hModel (θ : Γ) : Θ (0, θ) = θ.val ∧ T (0, θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [hv₀]
    exact ⟨by simp [linkDirection, hsphere θ], linkPolarNormalTransportAt_zero hsphere θ⟩
  obtain ⟨μ, η, hμ, hη, hRoot⟩ :=
    exists_uniform_unitAnnulusSliceIntersection_on_angular_overlaps C hsphere (1 / 2) 2 1
      (by norm_num) Θ T hU h0 (fun j => hΘ (C.index j)) (fun j => hT (C.index j))
      hModel G hG hCore
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  refine ⟨min μ r, η, lt_min hμ hr, hη, (ball_subset_ball (min_le_right _ _)).trans hball, ?_⟩
  intro h hh x hx a b ha hb
  exact hRoot x hx h (fun j => (hh j).mono (min_le_left _ _)) a b
    (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))

/-- A single horizontal height from the Simon witness gives the physical
normal intersections throughout the compact unit annulus. The root is unique
in a common neighborhood of the model variables, so roots computed in
different angular charts agree there. -/
theorem SimonLinkFamilyAgreement.exists_unitAnnulusHorizontalIntersections
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    ∃ (D : AnnularChartCover A) (G : Fin D.count → Set (ℝ × Vec l × Vec n)),
      (∀ j, IsOpen (G j)) ∧ (∀ j, unitAnnulusClosedChartCore D j (1 / 2) 2 1 ⊆ G j) ∧
      ∀ (U : Set ↥(linkDegreeOneSubspace A k)), IsOpen U → 0 ∈ U →
        ∀ (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ), v 0 = 0 →
          (∀ i : Fin A.count,
            ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
              (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) →
          (∀ i : Fin A.count,
            ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
              linkPolarNormalTransportAt (v z.1) (A.param i z.2)) (U ×ˢ (A.param i).source)) →
          let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
          let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
          ∃ μ η ε₀ : ℝ, 0 < μ ∧ 0 < η ∧ 0 < ε₀ ∧ ball 0 μ ⊆ U ∧
            ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n))
              (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
              0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
              SimonLinkFamilyAgreement chart U v b τ →
              ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
                (b y).val ∈ U ∧ ‖(b y).val‖ < μ ∧
                ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
                  (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h μ) ∧
                  IsHorizontalSimonPatch A (linkDirection (v (b y).val)) (fderiv ℝ Φ y)
                    (Φ y, y) (splitCoords d n '' (weight M).support)
                    (splitCoords d n '' regularSet (k + n) (weight M).support)
                    ρ (bound 2 (1 / 2) * ε * ρ ^ σ) h ∧
                  (∀ p : UnitAnnulusPhysicalBase Γ n, p.1 ∈ Icc (3 / 4) (3 / 2) → ‖p.2.2‖ ≤ 1 →
                    (Φ y, y) + ρ • unitAnnulusHorizontalGraph h p ∈
                      splitCoords d n '' regularSet (k + n) (weight M).support) ∧
                  ∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
                    ∀ (a : Vec d) (b : ↥(linkDegreeOneSubspace A k)), ‖a‖ < μ → ‖b‖ < μ →
                      ∃! z : UnitAnnulusPhysicalRoot Γ,
                        z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T h a b x z := by
  obtain ⟨D, G, hG, hCore, hCharts⟩ :=
    SimonLinkFamilyAgreement.exists_unitAnnulusHorizontalCharts chart n hsphere K hK bound
  refine ⟨D, G, hG, hCore, ?_⟩
  intro U hU h0 v hv₀ hΘ hT Θ T
  obtain ⟨μ, η, hμ, hη, hBall, hRoot⟩ :=
    exists_uniform_unitAnnulusSliceIntersection_for_linkFamily D hsphere hU h0 v hv₀ hΘ hT G hG hCore
  obtain ⟨ε₁, hε₁, hSmall⟩ := hCharts μ hμ
  have hK₂ : 0 < 2 * K := by positivity
  refine ⟨μ, η, min ε₁ (μ / (2 * K)), hμ, hη, lt_min hε₁ (div_pos hμ hK₂), hBall, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hε₀' hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨h, hh, hPatch, hReg⟩ :=
    hSmall σ τ ε M Φ b U v hσ hτ hτ₁ hε (hε₀'.trans (min_le_left _ _)) hSimon hAgree y hy ρ hρ hρτ
  have hy₂ : y ∈ ball (0 : Vec n) (2 * τ) :=
    ball_subset_ball (by linarith only [hτ] : τ ≤ 2 * τ) hy
  have hyσ : ‖y‖ ^ σ ≤ 1 :=
    Real.rpow_le_one (norm_nonneg y) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ
  have hKε : K * ε < μ := by
    have hεμ := (le_div_iff₀ hK₂).mp (hε₀'.trans (min_le_right _ _))
    linarith only [hεμ, hμ]
  have hb := ((hSimon.norm_linkParameter_le hτ hy₂).trans
    (mul_le_of_le_one_right (mul_nonneg hK.le hε) hyσ)).trans_lt hKε
  exact ⟨hAgree.parameter_mem y hy₂, hb, h, hh, hPatch, hReg, hRoot h hh⟩

end Schauder.Analyticity
