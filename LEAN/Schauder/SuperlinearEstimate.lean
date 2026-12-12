import Schauder.LinkWeightedDerivatives
import Schauder.StationaryLinkCone
import Schauder.HarmonicMapFixedEstimate

/-!
# Weighted Schauder estimate for superlinear modes

The effective radial dimension controls the drift and the indicial root.
The angular block determines the Sobolev spaces, operator graph, and spectral
gap independently of that radial parameter.
-/

namespace Schauder

open scoped ENNReal NNReal

noncomputable section

/-- The angular models used in the manuscript's superlinear estimates.
For a minimal link, `s` is the base Sobolev order. The round-sphere
harmonic-map block uses the fixed order `s = 4`. -/
inductive SuperlinearAngularModel where
  | minimalLink (l m s : ℕ) (Γ : Set (Vec (l + 1 + m)))
  | harmonicSphere

/-- The positive indicial root when the bottom eigenvalue is positive. -/
private def superlinearIndicialRoot (k : ℕ) (aStar : ℝ) : ℝ :=
  (Real.sqrt ((k : ℝ) ^ 2 + 4 * aStar) - (k : ℝ)) / 2

private theorem superlinearIndicialRoot_spec (k : ℕ) {aStar : ℝ}
    (ha : 0 < aStar) :
    let γ := superlinearIndicialRoot k aStar
    0 < γ ∧ γ * (γ + (k : ℝ)) = aStar := by
  dsimp [superlinearIndicialRoot]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdisc : 0 ≤ (k : ℝ) ^ 2 + 4 * aStar := by positivity
  have hs := Real.sq_sqrt hdisc
  have hlt : (k : ℝ) < Real.sqrt ((k : ℝ) ^ 2 + 4 * aStar) := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg hk (Real.sqrt_nonneg ((k : ℝ) ^ 2 + 4 * aStar)))
    nlinarith only [hprod, hs, ha]
  constructor
  · linarith
  · nlinarith only [hs]

/-- At the geometric radial dimension, the root recovered from the gap is
exactly the exponent used in the original geometric statement. -/
private theorem minimalLinkIndicialRoot (l m : ℕ)
    {Γ : Set (Vec (l + 1 + m))} (A : LinkAtlas l Γ) {αsp : ℝ}
    (hsp : is_spectral_exponent A (l + 1) αsp) :
    superlinearIndicialRoot (l + 1) (αsp * (αsp + ((l + 1 : ℕ) : ℝ))) = αsp := by
  have hαsp : 0 < αsp := hsp.1.1
  have hnonneg : 0 ≤ 2 * αsp + ((l + 1 : ℕ) : ℝ) := by positivity
  unfold superlinearIndicialRoot
  rw [show ((l + 1 : ℕ) : ℝ) ^ 2 +
      4 * (αsp * (αsp + ((l + 1 : ℕ) : ℝ))) =
      (2 * αsp + ((l + 1 : ℕ) : ℝ)) ^ 2 by ring,
    Real.sqrt_sq hnonneg]
  ring

private theorem harmonicSphereIndicialRoot :
    superlinearIndicialRoot 1 4 = (Real.sqrt 17 - 1) / 2 := by
  norm_num [superlinearIndicialRoot]

/-- The base part of the normalized equation, with derivatives in the
lowest of the three angular Sobolev spaces. -/
def normalizedSuperlinearBase {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (q : Point n → E) (p : Point n) : E :=
  (p.1 ^ 2) •
      (dirDeriv (radialDir n) (dirDeriv (radialDir n) q) p +
        ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) q) p) +
    (((k : ℝ) + 1) * p.1) • dirDeriv (radialDir n) q p

/-- Shared estimate formula. `E`, `E₁`, and `E₂` are the angular carriers at
orders `s`, `s + 1`, and `s + 2`. The two comparisons forget the extra
orders. For ambient carriers, the mode predicates select the block; for
already projected carriers they impose no additional condition. The
interior equation is written using the angular operator graph, rather
than supplied as a separate predicate. -/
private def superlinearEstimateAtExponent
    {E E₁ E₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (k n : ℕ) (α C : ℝ≥0) (γ : ℝ)
    (inBlock : E → Prop) (inBlock₂ : E₂ → Prop)
    (agrees₁ : E₁ → E → Prop) (agrees₂ : E₂ → E → Prop)
    (angularImage : E₂ → E → Prop) : Prop :=
  (α : ℝ) < min 1 γ →
    ∀ (q f : Point n → E),
      (∀ p ∈ cylinder n 1, inBlock (q p)) →
      ContDiffOn ℝ 2 q (cylinder n 1) →
      cylSup 1 q < ⊤ →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, ∃ u : E₂,
        agrees₂ u (q p) ∧ angularImage u (normalizedSuperlinearBase k q p - f p)) →
      let R : ℝ := 1 / 2
      let z := fun p : Point n => p.1 • q p
      ∃ (Q : Point n → E₂)
        (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => E₁)),
        (∀ p ∈ cylinder n R, agrees₂ (Q p) (q p)) ∧
        (∀ p ∈ cylinder n R, ∀ i : Fin (n + 1),
          agrees₁ (G p i) (rCylGradient q p i)) ∧
        (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
          (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z)) ∧
        (∀ y ∈ Metric.ball (0 : Vec n) R, ∃ (a : E₂) (b : E),
          has_spine_value R Q y a ∧
          has_spine_value 1 f y b ∧
          inBlock₂ a ∧
          angularImage a (-b) ∧
          (∀ a' : E₂, inBlock₂ a' → angularImage a' (-b) → a' = a)) ∧
        (∀ y ∈ Metric.ball (0 : Vec n) R, has_spine_value R G y 0) ∧
        (∀ y ∈ Metric.ball (0 : Vec n) R,
          has_spine_value R (rSqCylHessian q) y 0)

/-- Proposition 4.4 in normalized analytic form. The model selects the
concrete angular carriers and graph; `k` enters only through the base
operator and the indicial root. The constant precedes the atlas and PDE
data. This is a family of statements, not an assertion for every pairing
of radial dimension and angular model. The two manuscript applications
are the specializations below. -/
def proposition_4_4 (k n : ℕ) (_hk : 1 ≤ k) (_hn : 1 ≤ n)
    (model : SuperlinearAngularModel) : Prop :=
  ∀ (α : ℝ≥0) (_ : 0 < α), ∃ C : ℝ≥0,
    match model with
    | .minimalLink l m s Γ =>
      ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
        ∀ (αsp : ℝ), is_spectral_exponent A (l + 1) αsp →
          let aStar := αsp * (αsp + ((l + 1 : ℕ) : ℝ))
          superlinearEstimateAtExponent k n α C (superlinearIndicialRoot k aStar)
            (is_superlinear_section A (l + 1) (s := s))
            (is_superlinear_section A (l + 1) (s := s + 2))
            (agrees_at_lower_order A (show s ≤ s + 1 by omega))
            (agrees_at_lower_order A (show s ≤ s + 2 by omega))
            (has_shifted_jacobi_image A (l + 1) s)
    | .harmonicSphere =>
      ∀ (P : LinkAtlas 2 hmSphere),
        superlinearEstimateAtExponent
          (E := HmSobolev P 4) (E₁ := HmSobolev P 5) (E₂ := HmSobolev P 6)
          k n α C (superlinearIndicialRoot k 4)
          (fun _ => True) (fun _ => True)
          (fun u v => hmLowerJet P (show 4 ≤ 5 by decide) u.val = v.val)
          (fun u v => hmLowerJet P (show 4 ≤ 6 by decide) u.val = v.val)
          (has_hm_angular_image P (s := 4))

/-- Proposition 4.4 for the geometric minimal cone. The angular cutoff
is `μ > l` and the operator is `-𝒥Γ - l I`. At `k = l + 1`,
`minimalLinkIndicialRoot` recovers the strict range in terms of `αsp`. -/
def proposition_4_4_geometric : Prop :=
  ∀ (l m : ℕ) (_ : 1 ≤ l) (_ : 1 ≤ m)
    (Γ : Set (Vec (l + 1 + m)))
    (n s : ℕ) (hn : 1 ≤ n)
    (_ : (l : ℝ) / 2 + 2 < (s : ℝ)),
    proposition_4_4 (l + 1) n (by omega) hn (.minimalLink l m s Γ)

/-- The high angular block of the round-sphere harmonic-map estimate.
Here `k = 1`, the drift is `2r ∂r`, and `-(Δ^∇ + I)` acts on the
orthogonal complement of translations and rotations. The gap `4` gives
the indicial root `(√17 - 1) / 2`. No low-mode data are required. -/
def proposition_4_4_harmonic : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n), proposition_4_4 1 n (by decide) hn .harmonicSphere

end

end Schauder
