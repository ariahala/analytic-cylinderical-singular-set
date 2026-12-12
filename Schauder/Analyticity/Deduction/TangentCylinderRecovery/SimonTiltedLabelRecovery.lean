import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkNormalGraphImageUniqueness
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkParameterUniqueness
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2CompetitorNeighborhood
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGraphPolarNormalTransport
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraightening
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData

/-! # The Simon label of a tilted horizontal trace

The horizontal section determines the transverse link as an embedded image.
On a fixed neighborhood of the reference link this image determines the
spherical normal height and hence its normalized degree-one label.
-/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The horizontal trace vector formed from the radial translation trace, slice
label, and high-mode normal trace, before straightening the tilt. -/
def horizontalLinkTrace (chart : NormalizedLinkChart A k) (a : Vec d)
    (β : chart.domain) (χ : Γ → Vec d) (θ : Γ) : Vec d :=
  let v := (chart.height β).val
  a + linkDirection v θ + linkPolarNormalTransportAt v θ (χ θ)

/-- The trace is nonzero wherever its translation and transported normal
correction together have norm less than the unit model radius. -/
theorem horizontalLinkTrace_ne_zero (chart : NormalizedLinkChart A k) (a : Vec d)
    (β : chart.domain) (χ : Γ → Vec d) (θ : Γ) (hs : ‖θ.val‖ = 1)
    (hsmall : ‖a‖ + ‖linkPolarNormalTransportAt (chart.height β).val θ (χ θ)‖ < 1) :
    horizontalLinkTrace chart a β χ θ ≠ 0 := by
  let v := (chart.height β).val
  let w := linkPolarNormalTransportAt v θ (χ θ)
  have hu : ‖linkDirection v θ‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere v θ hs
  intro h
  change a + linkDirection v θ + w = 0 at h
  have he : linkDirection v θ = -(a + w) := eq_neg_of_add_eq_zero_left (by
    simpa only [add_left_comm, add_comm, add_assoc] using h)
  have hb := norm_add_le a w
  rw [he, norm_neg] at hu
  exact (not_le_of_gt hsmall) (hu ▸ hb)

private theorem NormalizedLinkChart.exists_ball_height_norm_lt (chart : NormalizedLinkChart A k)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : chart.domain, b.val ∈ ball 0 r → ∀ θ, ‖((chart.height b).val θ).val‖ < η := by
  obtain ⟨K, hK, hCover, _⟩ := (annularChartCover A).exists_compact_cores_containing_doubled_balls
  let zero : chart.domain := ⟨0, chart.zero_mem⟩
  have h : ∀ᶠ b : chart.domain in 𝓝 zero, ∀ (i : Fin A.count), ∀ p ∈ K i,
      ‖iteratedFDeriv ℝ 0 (fun q => ((chart.height b).val (A.param i q)).val) p‖ < η :=
    eventually_all.mpr fun i => chart.height_tendsto i (K i) (hK i).1 (hK i).2 0 (by decide) η hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r, hr, fun b hb θ => ?_⟩
  obtain ⟨i, p, hp, rfl⟩ := hCover θ
  simpa only [norm_iteratedFDeriv_zero] using hball b hb i p (interior_subset hp)

/-- The local inverse from embedded link images to the angular label. Its
values on images outside the model neighborhood are immaterial. -/
theorem NormalizedLinkChart.exists_labelDecoder_of_link_image (chart : NormalizedLinkChart A k)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ (D : Set (Vec d) → ↥(linkDegreeOneSubspace A k)) (r : ℝ), 0 < r ∧
      ∀ b : chart.domain, b.val ∈ ball 0 r → D (range (linkDirection (chart.height b).val)) = b.val := by
  classical
  obtain ⟨η, hη, hinj⟩ := exists_normalSection_eq_of_range_linkDirection_eq A hs
  obtain ⟨r, hr, hsmall⟩ := chart.exists_ball_height_norm_lt hη
  let R (S : Set (Vec d)) (b : chart.domain) :=
    b.val ∈ ball 0 r ∧ range (linkDirection (chart.height b).val) = S
  let D (S : Set (Vec d)) : ↥(linkDegreeOneSubspace A k) :=
    if h : ∃ b, R S b then (Classical.choose h).val else 0
  refine ⟨D, r, hr, ?_⟩
  intro b hb
  let S := range (linkDirection (chart.height b).val)
  have hex : ∃ c, R S c := ⟨b, hb, rfl⟩
  change D S = b.val
  rw [show D S = (Classical.choose hex).val by simp only [D, dif_pos hex]]
  obtain ⟨hc, hS⟩ := Classical.choose_spec hex
  have hheight : chart.height (Classical.choose hex) = chart.height b :=
    Subtype.ext (hinj _ _ (hsmall _ hc) (hsmall _ hb) hS)
  exact congrArg Subtype.val (chart.height_injective hheight)

/-- Simon’s Hölder bound keeps all labels on the doubled ball inside any
prescribed model radius after one choice of the excess threshold. -/
theorem exists_simonExcessThreshold_for_linkLabel {r : ℝ} (hr : 0 < r) (C : ℝ) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (chart : NormalizedLinkChart A k) (n : ℕ) (σ τ ε : ℝ)
      (bound : ℕ → ℝ → ℝ) (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ C ε bound →
      ∀ y ∈ ball 0 (2 * τ), (b y).val ∈ ball 0 r := by
  refine ⟨r / (2 * C), by positivity, ?_⟩
  intro chart n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε₀ hSimon y hy
  have hp := hSimon.parameters_holder y hy 0 (mem_ball_self (by linarith : 0 < 2 * τ))
  have hb := (norm_snd_le ((fderiv ℝ Φ y, (b y).val) - (fderiv ℝ Φ 0, (b 0).val))).trans hp
  have hb' : ‖(b y).val‖ ≤ C * ε * ‖y‖ ^ σ := by
    simpa only [Prod.snd_sub, hSimon.link_zero, sub_zero, dist_zero_right] using hb
  have hscale := Real.rpow_le_one (norm_nonneg y) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ
  have hCe : C * ε < r := by
    have he := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hε₀
    linarith only [he, hr]
  exact mem_ball_zero_iff.mpr ((hb'.trans (mul_le_of_le_one_right (mul_nonneg hC.le hε) hscale)).trans_lt hCe)

/-- A single decoder reads the original Simon label from the straightened
horizontal trace on the entire doubled spine ball. The excess threshold is
chosen before the witness. The reconstruction hypothesis is the horizontal
cylinder identity supplied by the nonlinear slice at the tangent limit. -/
theorem NormalizedLinkChart.exists_simonLabel_from_tiltedTrace (chart : NormalizedLinkChart A k)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ D : Set (Vec d) → ↥(linkDegreeOneSubspace A k), ∀ C : ℝ, 0 < C →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τ ε : ℝ) (bound : ℕ → ℝ → ℝ)
        (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
        SimonData chart M Φ b σ τ C ε bound →
        ∀ y ∈ ball 0 (2 * τ), ∀ (a : Vec d) (β : chart.domain) (χ : Γ → Vec d),
          let Ξ := horizontalLinkTrace chart a β χ
          let L := fderiv ℝ Φ y
          (∀ θ, Ξ θ ≠ 0) → horizontalSliceCylinder L Ξ = centeredCylinder L (chart.height (b y)).val →
          D (range (straightenedHorizontalDirection L Ξ)) = (b y).val := by
  obtain ⟨D, r, hr, hD⟩ := chart.exists_labelDecoder_of_link_image hs
  refine ⟨D, fun C hC => ?_⟩
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_simonExcessThreshold_for_linkLabel (A := A) (k := k) hr C hC
  refine ⟨ε₀, hε₀, ?_⟩
  intro n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon y hy a β χ Ξ L hΞ hgeom
  rw [range_straightenedHorizontalDirection_eq L Ξ _ hs hΞ hgeom]
  exact hD (b y) (hsmall chart n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon y hy)

end

end Schauder.Analyticity
