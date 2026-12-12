import Schauder.Geometry.Link.Charts.LinkCompactChartCover

/-!
# Annular comparison in Proposition 2.6(iii)

The parametrized base annulus has radial bounds `ρ / 4` and `4 * ρ`. The
support identity uses the smaller *ambient* annulus. On the fixed unit
annulus we use the equivalent chart norm on normal sections obtained by
differentiating all ambient components in radial, angular and axial chart
coordinates. Compact chart cores are fixed once for the reference link.
-/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- A finite collection of precompact balls in the link atlas whose images cover the link. -/
structure AnnularChartCover (A : LinkAtlas l Γ) where
  count : ℕ
  index : Fin count → Fin A.count
  center : Fin count → Vec l
  radius : Fin count → ℝ
  good : ∀ i, 0 < radius i ∧ closedBall (center i) (2 * radius i) ⊆ (A.param (index i)).source
  covers : ∀ θ : Γ, ∃ i, θ ∈ A.param (index i) '' ball (center i) (radius i)

/-- Choose coordinates for measuring Hölder norms, independently of the surface,
center, scale, and the order of differentiation. -/
def annularChartCover (A : LinkAtlas l Γ) : AnnularChartCover A :=
  Classical.choice (show Nonempty (AnnularChartCover A) from by
    obtain ⟨k, i, x, r, h, hc⟩ := A.exists_finite_precompact_chart_ball_cover (M := 2) (by norm_num)
    exact ⟨⟨k, i, x, r, h, hc⟩⟩)

/-- The closed enlarged base annulus in the coordinates of the comparison cylinder. -/
def closedAnnularBase (ρ : ℝ) : Set (ℝ × Γ × Vec n) :=
  {p | ρ / 4 ≤ p.1 ∧ p.1 ≤ 4 * ρ ∧ ‖p.2.2‖ ≤ 4 * ρ}

/-- The smaller open region in ambient space on which the two sets agree. -/
def annularSolid (ρ : ℝ) : Set (Vec d × Vec n) :=
  {x | ρ / 2 < ‖x.1‖ ∧ ‖x.1‖ < 2 * ρ ∧ ‖x.2‖ < 2 * ρ}

/-- The rescaled height in a chart, differentiated in all three groups of variables. -/
def scaledChartHeight (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : ℝ × Γ × Vec n → Vec d) (ρ : ℝ) (p : ℝ × Vec l × Vec n) : Vec d :=
  ρ⁻¹ • u (ρ * p.1, (A.param i) p.2.1, ρ • p.2.2)

/-- Bounds on all derivatives through order `j` and the two-point Hölder
bound on the top derivative on one compact chart core of the unit annulus.
The maximum of the component bounds is an equivalent finite-atlas Hölder norm. -/
def ChartJetBound (f : ℝ × Vec l × Vec n → Vec d) (x : Vec l) (r : ℝ)
    (j : ℕ) (γ K : ℝ) : Prop :=
  let Q : Set (ℝ × Vec l × Vec n) :=
    {p | 1 / 4 < p.1 ∧ p.1 < 4 ∧ p.2.1 ∈ closedBall x r ∧ ‖p.2.2‖ < 4}
  (∀ a ≤ j, ∀ p ∈ Q, ‖iteratedFDeriv ℝ a f p‖ ≤ K) ∧
    ∀ p ∈ Q, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j f q‖ ≤ K * dist p q ^ γ

/-- The annular conclusion of Proposition 2.6(iii), equations
`aligned-coordinates` and `annular-conclusion-S`. The caller supplies the
actual deformed link parametrization and the alignment about the center.
A single height on each annulus works simultaneously for all orders and
Hölder exponents. The constants are supplied before centers and scales. -/
def AnnularComparison {B : Type*} (A : LinkAtlas l Γ) (Θ : B → Γ → Vec d) (b : Vec n → B)
    (align : Vec n → (Vec d × Vec n) → Vec d × Vec n)
    (support regular : Set (Vec d × Vec n)) (τ ε σ : ℝ) (bound : ℕ → ℝ → ℝ) : Prop :=
  ∀ y₀ ∈ ball (0 : Vec n) τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
    let θb := Θ (b y₀)
    let S := align y₀ '' support
    let Reg := align y₀ '' regular
    ∃ (W : Set (ℝ × Γ × Vec n)) (u : ℝ × Γ × Vec n → Vec d),
      let graph := fun p : ℝ × Γ × Vec n => (p.1 • θb p.2.1 + u p, p.2.2)
      IsOpen W ∧ closedAnnularBase ρ ⊆ W ∧ (∀ p ∈ W, 0 < p.1) ∧
      (∀ p ∈ W, u p ∈ sphericalNormalFiber (range θb) ⟨θb p.2.1, mem_range_self _⟩) ∧
      (∀ i : Fin A.count,
        ContDiffOn ℝ ∞ (fun p : ℝ × Vec l × Vec n => u (p.1, A.param i p.2.1, p.2.2))
          {p | p.2.1 ∈ (A.param i).source ∧ (p.1, A.param i p.2.1, p.2.2) ∈ W}) ∧
      InjOn graph W ∧ graph '' W ⊆ S ∧
      (graph '' W) ∩ annularSolid ρ = S ∩ annularSolid ρ ∧
      S ∩ annularSolid ρ ⊆ Reg ∧
      ∀ j : ℕ, 2 ≤ j → ∀ γ : ℝ, 0 < γ → γ < 1 →
        let cover := annularChartCover A
        ∀ i : Fin cover.count, ChartJetBound (scaledChartHeight A (cover.index i) u ρ)
          (cover.center i) (cover.radius i) j γ (bound j γ * ε * ρ ^ σ)

end

end Schauder.Analyticity
