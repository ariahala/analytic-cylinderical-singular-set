import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedLabelRecovery
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkNormalizedPolynomialMoments
import Mathlib.Analysis.Analytic.Constructions

/-! # Recovery by analytic area moments of the straightened trace -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- An angular parametrization embeds the link and has smooth charts
with injective differential. -/
def RegularAngularLinkEmbedding (A : LinkAtlas l Γ) (φ : Γ → Vec d) : Prop :=
  Topology.IsEmbedding φ ∧
    (∀ i k, ContDiffOn ℝ (k : ℕ) (fun q => φ (A.param i q)) (A.param i).source) ∧
    ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ (A.param i q)) p)

/-- Uniform position and first angular derivatives on the compact chart
cores, with real-analytic dependence on the spine variable. -/
def AnalyticAngularFirstJetsOn {n : ℕ} (C : AnnularChartCover A)
    (ψ : Vec n → Γ → Vec d) (S : Set (Vec n)) : Prop :=
  ∃ (Y : ∀ j, Vec n → C.curvatureChartCore j →ᵇ Vec d)
    (T : ∀ j, Fin l → Vec n → C.curvatureChartCore j →ᵇ Vec d),
    (∀ j, AnalyticOnNhd ℝ (Y j) S) ∧ (∀ j a, AnalyticOnNhd ℝ (T j a) S) ∧
    ∀ y ∈ S, ∀ j (q : C.curvatureChartCore j), Y j y q = ψ y (A.param (C.index j) q) ∧
      ∀ a, T j a y q = chartPartial a (fun p => ψ y (A.param (C.index j) p)) q

/-- Regular embedded angular slices whose positions and first chart partials
depend real analytically on the spine variable in the uniform norm. -/
def RegularAnalyticLinkTraceOn {n : ℕ} (C : AnnularChartCover A)
    (ψ : Vec n → Γ → Vec d) (S : Set (Vec n)) : Prop :=
  (∀ y ∈ S, RegularAngularLinkEmbedding A (ψ y)) ∧ AnalyticAngularFirstJetsOn C ψ S

/-- A polynomial moment of the measured image is analytic on an open set
where the angular parametrization has analytic uniform first jets. -/
theorem RegularAnalyticLinkTraceOn.analyticOnNhd_polynomialMoment {n : ℕ}
    {C : AnnularChartCover A} {ψ : Vec n → Γ → Vec d} {S : Set (Vec n)}
    (hψ : RegularAnalyticLinkTraceOn C ψ S) (hS : IsOpen S) (P : MvPolynomial (Fin d) ℝ) :
    AnalyticOnNhd ℝ (fun y => embeddedLinkPolynomialMoment l (range (ψ y)) P) S := by
  obtain ⟨he, Y, T, hY, hT, hrep⟩ := hψ
  intro y hy
  exact analyticAt_embeddedLinkPolynomialMoment_of_uniformJets C ψ P
    (Filter.Eventually.mono (hS.mem_nhds hy) fun z hz => he z hz) Y T
    (fun j => hY j y hy) (fun j a => hT j a y hy)
    (Filter.Eventually.mono (hS.mem_nhds hy) fun z hz => hrep z hz)

/-- Analytic recovery from polynomial area measurements. The inputs about
moments are stated for the actual embedded images: analyticity and an
injective first derivative at the reference chart, and analyticity of the
observed moments on the trace domain. The cylinder reconstruction proves
their equality at the unknown Simon label. -/
theorem NormalizedLinkChart.analyticOnNhd_simonLabel_of_tiltedTrace_moments
    (chart : NormalizedLinkChart A k) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {m : ℕ}
    (P : Fin m → MvPolynomial (Fin d) ℝ)
    (hm : AnalyticAt ℝ (chart.polynomialMoments P) 0)
    (hinj : Function.Injective (fderiv ℝ (chart.polynomialMoments P) 0)) (C : ℝ) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τ ε : ℝ) (bound : ℕ → ℝ → ℝ)
      (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ C ε bound →
      ∀ (S : Set (Vec n)), IsOpen S → S ⊆ ball 0 (2 * τ) →
      ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
        let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
        let L := fun y => fderiv ℝ Φ y
        (∀ y ∈ S, (∀ θ, Ξ y θ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
          centeredCylinder (L y) (chart.height (b y)).val) →
        AnalyticOnNhd ℝ (fun y i => embeddedLinkPolynomialMoment l
          (range (straightenedHorizontalDirection (L y) (Ξ y))) (P i)) S →
        AnalyticOnNhd ℝ (fun y => (b y).val) S := by
  classical
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let _ : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.complete ℝ _
  obtain ⟨D, r, hr, hD⟩ := exists_analytic_linkMomentDecoder_of_injective (chart.polynomialMoments P) _
    hm hm.differentiableAt.hasFDerivAt hinj
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_simonExcessThreshold_for_linkLabel (A := A) (k := k) hr C hC
  refine ⟨ε₀, hε₀, ?_⟩
  intro n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub a β χ Ξ L hgeom hobs
  let obs (y : Vec n) (i : Fin m) := embeddedLinkPolynomialMoment l
    (range (straightenedHorizontalDirection (L y) (Ξ y))) (P i)
  have heq (y : Vec n) (hy : y ∈ S) : obs y = chart.polynomialMoments P (b y).val := by
    funext i
    have hR := range_straightenedHorizontalDirection_eq (L y) (Ξ y) _ hs (hgeom y hy).1 (hgeom y hy).2
    simp only [obs, hR, NormalizedLinkChart.polynomialMoments, NormalizedLinkChart.polynomialMoment,
      dite_eq_left (b y).property]
  have hdec (y : Vec n) (hy : y ∈ S) : D (obs y) = (b y).val ∧ AnalyticAt ℝ D (obs y) := by
    rw [heq y hy]
    exact hD _ (hsmall chart n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon y (hsub hy))
  have hcomp : AnalyticOnNhd ℝ (D ∘ obs) S := fun y hy => (hdec y hy).2.comp (hobs y hy)
  exact hcomp.congr hS (fun y hy => (hdec y hy).1)

/-- Recovery of the original Simon label as a real-analytic spine map from
a regular analytic parametrization of the straightened horizontal trace.
The finite polynomial measurements and their local inverse are constructed
from the reference link and its degree-one integrability. -/
theorem NormalizedLinkChart.analyticOnNhd_simonLabel_from_tiltedTrace
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τ ε : ℝ) (bound : ℕ → ℝ → ℝ)
      (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      ∀ (S : Set (Vec n)), IsOpen S → S ⊆ ball 0 (2 * τ) →
      ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
        let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
        let L := fun y => fderiv ℝ Φ y
        (∀ y ∈ S, (∀ θ, Ξ y θ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
          centeredCylinder (L y) (chart.height (b y)).val) →
        RegularAnalyticLinkTraceOn C (fun y => straightenedHorizontalDirection (L y) (Ξ y)) S →
        AnalyticOnNhd ℝ (fun y => (b y).val) S := by
  obtain ⟨m, P, hm, hinj⟩ := chart.exists_nondegenerate_polynomialMoments hs hk hmin hint
  obtain ⟨ε₀, hε₀, h⟩ := chart.analyticOnNhd_simonLabel_of_tiltedTrace_moments hs P hm hinj K hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub a β χ Ξ L hgeom htrace
  apply h n σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub a β χ hgeom
  exact fun y hy => AnalyticAt.pi fun i => htrace.analyticOnNhd_polynomialMoment hS (P i) y hy

end

end Schauder.Analyticity
