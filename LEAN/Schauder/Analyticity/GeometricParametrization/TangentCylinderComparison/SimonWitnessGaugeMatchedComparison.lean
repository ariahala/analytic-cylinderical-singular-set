import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionSmoothMatching
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMomentDerivative
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalFamilyComparison

/-! # Gauge moments on the horizontal comparison witness -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 2600000 in
/-- The horizontal height used for the all-order comparison with Simon's
tangent cylinder also defines the unique physical roots and differentiable
gauge moments on the compact unit annulus, with a prescribed upper bound on
the common tolerance. -/
theorem SimonLinkFamilyAgreement.exists_horizontalHolderComparison_with_gaugeMoments_hasFDerivAt
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
    let C := annularChartCover A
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
          ∀ δmax : ℝ, 0 < δmax →
          ∃ (B : ℕ → ℝ) (μ η ε₀ : ℝ),
            (∀ N, 0 ≤ B N) ∧ 0 < μ ∧ μ ≤ δmax ∧ 0 < η ∧ 0 < ε₀ ∧ ball 0 μ ⊆ U ∧
            ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n))
              (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
              0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
              SimonLinkFamilyAgreement chart U v b τ →
              ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
                (b y).val ∈ U ∧ ‖(b y).val‖ < μ ∧
                ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
                  (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h μ ∧
                    UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
                      (tangentHorizontalHeight (fderiv ℝ Φ y) (linkDirection (v (b y).val))) μ) ∧
                  (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h μ) ∧
                  IsHorizontalSimonPatch A (linkDirection (v (b y).val)) (fderiv ℝ Φ y)
                    (Φ y, y) (splitCoords d n '' (weight M).support)
                    (splitCoords d n '' regularSet (k + n) (weight M).support)
                    ρ (bound 2 (1 / 2) * ε * ρ ^ σ) h ∧
                  HorizontalSimonHolderComparison C h (fderiv ℝ Φ y) (linkDirection (v (b y).val))
                    B (ε * ρ ^ σ) ∧
                  (∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
                    ∀ t ∈ ball (0 : Trial) μ, ∃! z : UnitAnnulusPhysicalRoot Γ,
                      z ∈ ball (unitAnnulusPhysicalModel x) η ∧
                        UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 x z) ∧
                  ∀ r ∈ Icc (1 / 2 : ℝ) 2, ∀ Y ∈ closedBall (0 : Vec n) 1,
                    ∃ (f : Trial → C(Γ, Vec d)) (df : Trial → C(Γ, Trial →L[ℝ] Vec d)),
                      (∀ t ∈ ball (0 : Trial) μ, ∀ θ : Γ,
                        (∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, Y)) η,
                          UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 (r, θ, Y) z →
                            f t θ = z.2.2) ∧
                        df t θ = fderiv ℝ (fun a : Trial => f a θ) t) ∧
                      ∀ t ∈ ball (0 : Trial) μ,
                        HasFDerivAt (fun a => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f a)))
                          ((unitAnnulusGaugeMoments A hsphere k).comp
                            ((linkContinuousJetL A).comp (continuousMapPointwiseLinear (df t)))) t := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
  let C := annularChartCover A
  obtain ⟨D, parent, hidx, hCore⟩ := C.exists_inner_horizontal_cover n
  let G : Fin D.count → Set (ℝ × Vec l × Vec n) := fun j => witnessHorizontalDomain C (parent j)
  have hG (j : Fin D.count) : IsOpen (G j) := isOpen_witnessHorizontalDomain C (parent j)
  refine ⟨D, G, hG, hCore, ?_⟩
  intro U hU h0 v hv₀ hΘ hT Θ T δmax hδmax
  have hModel (θ : Γ) : Θ (0, θ) = θ.val ∧ T (0, θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [hv₀]
    exact ⟨by simp [linkDirection, hsphere θ], linkPolarNormalTransportAt_zero hsphere θ⟩
  obtain ⟨δ, η, hδ, hη, hIntersection⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersectionSmoothMatching D hsphere (1 / 2) 2 1
      (by norm_num) Θ T hU h0 (fun j => hΘ (D.index j)) (fun j => hT (D.index j))
      hModel G hG hCore
  obtain ⟨rU, hrU, hUball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let μ := min (min δ rU) δmax
  have hμ : 0 < μ := lt_min (lt_min hδ hrU) hδmax
  have hμmin : μ ≤ min δ rU := min_le_left _ _
  have hμδ : μ ≤ δ := hμmin.trans (min_le_left _ _)
  have hμU : μ ≤ rU := hμmin.trans (min_le_right _ _)
  have hμmax : μ ≤ δmax := min_le_right _ _
  have hTrial : ball (0 : Trial) μ ⊆ ball 0 δ := ball_subset_ball hμδ
  obtain ⟨B, hB, hComparison⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalHolderComparison chart n hsphere K hK bound hU h0 v hΘ
  obtain ⟨ε₁, hε₁, hSmall⟩ := hComparison μ hμ
  have hK₂ : 0 < 2 * K := by positivity
  refine ⟨B, μ, η, min ε₁ (μ / (2 * K)), hB, hμ, hμmax, hη, lt_min hε₁ (div_pos hμ hK₂),
    (ball_subset_ball hμU).trans hUball, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hε₀ hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨h, hPatch, hh, hHolder⟩ :=
    hSmall σ τ ε M Φ b hσ hτ hτ₁ hε (hε₀.trans (min_le_left _ _)) hSimon hAgree y hy ρ hρ hρτ
  have hy₂ : y ∈ ball (0 : Vec n) (2 * τ) :=
    ball_subset_ball (by linarith only [hτ] : τ ≤ 2 * τ) hy
  have hyσ : ‖y‖ ^ σ ≤ 1 :=
    Real.rpow_le_one (norm_nonneg y) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ
  have hKε : K * ε < μ := by
    have hεμ := (le_div_iff₀ hK₂).mp (hε₀.trans (min_le_right _ _))
    linarith only [hεμ, hμ]
  have hb := ((hSimon.norm_linkParameter_le hτ hy₂).trans
    (mul_le_of_le_one_right (mul_nonneg hK.le hε) hyσ)).trans_lt hKε
  have hhD (j : Fin D.count) : UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h μ := by
    rw [hidx j]
    exact (hh (parent j)).1
  obtain ⟨hRoot, hMatch⟩ := hIntersection h (fun j => (hhD j).mono hμδ)
  refine ⟨hAgree.parameter_mem y hy₂, hb, h, hh, hhD, hPatch, hHolder, ?_, ?_⟩
  · intro x hx t ht
    exact hRoot x hx t (hTrial ht)
  · intro r hr Y hY
    obtain ⟨F, hF, hSmooth⟩ := hMatch r hr Y hY
    let S := ball (0 : Trial) μ
    have hS : IsOpen S := isOpen_ball
    have hChart : ∀ t ∈ S, ∀ θ, UnitAnnulusChartSmoothAt A F (t, θ) :=
      fun t ht θ => hSmooth t (hTrial ht) θ
    obtain ⟨f, df, hf, hDeriv⟩ :=
      Schauder.Analyticity.exists_unitAnnulusGaugeMoments_hasFDerivAt A hsphere k hS F hChart
    refine ⟨f, df, ?_, hDeriv⟩
    intro t ht θ
    obtain ⟨htf, htdf⟩ := hf t ht θ
    refine ⟨?_, ?_⟩
    · intro z hz hZ
      exact htf.trans (hF t (hTrial ht) θ z hz hZ)
    · have hNear : ∀ᶠ a : Trial in 𝓝 t, a ∈ S := hS.mem_nhds ht
      have hEq : (fun a : Trial => F (a, θ)) =ᶠ[𝓝 t] (fun a : Trial => f a θ) :=
        hNear.mono fun a ha => (hf a ha θ).1.symm
      exact htdf.trans hEq.fderiv_eq

end Schauder.Analyticity
