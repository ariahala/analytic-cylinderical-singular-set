import Schauder.Geometry.Link.Spectral.LinkSpectrum

/-!
# Comparing Sobolev orders and evaluating the link Jacobi operator

The chart jet of an `H^s` section contains every derivative order through `s`.
Read its lower-order components by reindexing, without differentiating an
almost-everywhere representative.

At order zero, the graph of the Jacobi operator can be read directly from the
stored value and second derivative components. On each integration cell all
components have the same fourth-root determinant weight. The normal Laplacian
trace and the pointwise linear potential therefore act directly on the
weighted components.
-/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Read the order-`j` component in chart `i` on the indicated tuple of
projected ambient directions. The order bound selects a component actually
present in the jet. -/
def linkJetComponent (A : LinkAtlas l Γ) {s : ℕ} (u : LinkSobolev A s)
    (j : ℕ) (hj : j ≤ s) (i : Fin A.count) (a : Fin j → Fin d) :
    Lp (Vec d) 2 (volume : Measure (Vec l)) :=
  u.val ⟨⟨j, Nat.lt_succ_of_le hj⟩, (i, a)⟩

/-- Forget derivative orders above `r`. The result is in the ambient jet
space, so order zero can be passed directly to the spectral projection. -/
def lowerLinkJet (A : LinkAtlas l Γ) {r s : ℕ} (h : r ≤ s)
    (u : LinkSobolev A s) : LinkJetL2 A r :=
  WithLp.toLp 2 (fun t : LinkJetIndex A r =>
    linkJetComponent A u t.1.val
      (le_trans (Nat.le_of_lt_succ t.1.isLt) h) t.2.1 t.2.2)

/-- Agreement of two Sobolev sections under the order-forgetting map. -/
def agrees_at_lower_order (A : LinkAtlas l Γ) {r s : ℕ} (h : r ≤ s)
    (u : LinkSobolev A s) (v : LinkSobolev A r) : Prop :=
  lowerLinkJet A h u = v.val

/-- Superlinear mode condition for a Sobolev section, imposed in angular
`L²` rather than using the higher-order Sobolev inner product. -/
def is_superlinear_section (A : LinkAtlas l Γ) (k : ℕ) {s : ℕ}
    (u : LinkSobolev A s) : Prop :=
  let u₀ := lowerLinkJet A (Nat.zero_le s) u
  superlinearProjection A k u₀ = u₀

/-- The equation `v = (-𝒥Γ - shift • I) u` in angular `L²`, using the
stored order-zero value and order-two tensor of `u`. Both sides carry the
same chart weight. The scalar `shift` is independent of the radial dimension;
zero gives the unshifted negative Jacobi operator. -/
def has_jacobi_value (A : LinkAtlas l Γ) (shift : ℝ) {r s : ℕ}
    (hr : 2 ≤ r) (u : LinkSobolev A r) (v : LinkSobolev A s) : Prop :=
  ∀ i : Fin A.count, ∀ᵐ p ∂(volume : Measure (Vec l)),
    ∀ hp : p ∈ A.integrationCell i,
      let x : (A.param i).source := ⟨p, hp.1⟩
      let u₀ := (linkJetComponent A u 0 (Nat.zero_le _) i Fin.elim0) p
      let v₀ := (linkJetComponent A v 0 (Nat.zero_le _) i Fin.elim0) p
      let lap := ∑ a : Fin d,
        (linkJetComponent A u 2 hr i (fun _ => a)) p
      let potential := ∑ a : Fin d, ∑ b : Fin d,
        let B := linkSecondFormFrame A i x a b
        ⟪B, u₀⟫_ℝ • B
      v₀ = -lap - potential - shift • u₀

/-- The equation `v = (-𝒥Γ - (k-1) I) u` in angular `L²`, for the
Jacobi operator shifted by the degree-one eigenvalue. -/
def has_shifted_jacobi_value (A : LinkAtlas l Γ) (k : ℕ) {r s : ℕ}
    (hr : 2 ≤ r) (u : LinkSobolev A r) (v : LinkSobolev A s) : Prop :=
  has_jacobi_value A ((k : ℝ) - 1) hr u v

/-- The shifted Jacobi graph with input in `H^(s+2)` and image in `H^s`. -/
def has_shifted_jacobi_image (A : LinkAtlas l Γ) (k s : ℕ)
    (u : LinkSobolev A (s + 2)) (v : LinkSobolev A s) : Prop :=
  has_shifted_jacobi_value A k (show 2 ≤ s + 2 by omega) u v

/-- The radial and tangential part of the superlinear equation,
`r² (∂rr + Δy) q + (k + 1) r ∂r q`, with derivatives taken in `H^s`. -/
def superlinearDifferentialPart (A : LinkAtlas l Γ) (k : ℕ) {n s : ℕ}
    (q : Point n → LinkSobolev A s) (p : Point n) : LinkSobolev A s :=
  (p.1 ^ 2) •
      (dirDeriv (radialDir n) (dirDeriv (radialDir n) q) p +
        ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) q) p) +
    (((k : ℝ) + 1) * p.1) • dirDeriv (radialDir n) q p

/-- The interior equation `r² (∂rr + Δy) q + (k + 1) r ∂r q - 𝔸₊ q = f`
on the unit cylinder. At each point, an `H^(s+2)` value agrees with `q`
in `H^s`, and its shifted Jacobi image is the differential part minus `f`.
No differentiability into `H^(s+2)` is required. -/
def satisfies_superlinear_equation (A : LinkAtlas l Γ) (k : ℕ) {n s : ℕ}
    (q f : Point n → LinkSobolev A s) : Prop :=
  ∀ p ∈ cylinder n 1,
    ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
      has_shifted_jacobi_image A k s u
        (superlinearDifferentialPart A k q p - f p)

end

end Schauder
