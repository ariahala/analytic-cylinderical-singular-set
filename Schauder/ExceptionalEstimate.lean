import Schauder.LinkWeightedDerivatives
import Schauder.StationaryLinkCone

/-!
# Weighted Schauder estimate for exceptional modes

The exceptional range is formed in the order-zero angular Hilbert space
by subtracting the superlinear projection from the projection off the
translation and degree-one modes. The cylinder equation and estimates
use the higher angular Sobolev orders.
-/

namespace Schauder

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Order-zero jets of the normal projections of constant ambient vectors.
The chart weight and integration cell are the same as for the angular
Sobolev jets. -/
def linkTranslationJets (A : LinkAtlas l Γ) : Set (LinkJetL2 A 0) :=
  {v | ∃ c : Vec d, ∀ t : LinkJetIndex A 0,
    ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = (A.integrationCell t.2.1).indicator (fun x =>
        let chart := A.param t.2.1
        let normal := (sphericalNormalFiber Γ (chart x)).orthogonalProjectionOnto c
        Real.sqrt (Real.sqrt (linkChartMetric chart x).det) • normal.val) p}

/-- The orthogonal projection `P_H` off the translation modes and the
eigenspace of `-𝒥Γ` at `k - 1`. Subtract the projection onto their closed
span in the order-zero Hilbert space. -/
def linkHighProjection (A : LinkAtlas l Γ) (k : ℕ) (v : LinkJetL2 A 0) :
    LinkJetL2 A 0 := by
  classical
  let S := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  have hS : IsClosed (S : Set (LinkJetL2 A 0)) := isClosed_closure
  letI : CompleteSpace S := hS.completeSpace_coe
  exact v - (S.orthogonalProjectionOnto v).val

/-- The range of `Π_< = P_H - Π_>` on angular `L²`. Use `LinkSobolev A 0`
as the input carrier so the range does not include extraneous chart data
from the ambient jet space. -/
def exceptionalLinkRange (A : LinkAtlas l Γ) (k : ℕ) : Set (LinkJetL2 A 0) :=
  Set.range (fun v : LinkSobolev A 0 =>
    linkHighProjection A k v.val - superlinearProjection A k v.val)

/-- The angular `L²` coefficient of a Sobolev section against an
order-zero angular jet. -/
def linkModeCoeff (A : LinkAtlas l Γ) {s : ℕ} (u : LinkSobolev A s)
    (v : LinkJetL2 A 0) : ℝ :=
  ⟪lowerLinkJet A (Nat.zero_le s) u, v⟫_ℝ

/-- The interior equation `ℒ_H (r q) = r⁻¹ f` with a pointwise
`H^(s+2)` lift, as used when the source statement requires that angular
regularity. The shifted Jacobi image is `r ℒ₀(r q) - (k - 1) q - f`. -/
def satisfies_exceptional_equation (A : LinkAtlas l Γ) (k : ℕ) {n s : ℕ}
    (q f : Point n → LinkSobolev A s) : Prop :=
  let z := fun p : Point n => p.1 • q p
  ∀ p ∈ cylinder n 1,
    ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
      has_shifted_jacobi_image A k s u
        (p.1 • translationOp k z p - ((k : ℝ) - 1) • q p - f p)

/-- Proposition 4.7 (exceptional modes): the interior weighted estimate
with anchor `‖r q‖_(∞,s;1)`, the spine formula for each exceptional
eigenmode coefficient, and zero traces of both weighted derivatives.
The equation uses the order-two jets of `q` itself. The constant is
uniform over atlases of the same link. -/
def proposition_4_7 : Prop :=
  ∀ (k m : ℕ) (hk : 2 ≤ k) (_ : 1 ≤ m)
    (Γ : Set (Vec (k + m)))
    (n s : ℕ) (_ : 1 ≤ n)
    (hs : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ))
    (α : ℝ≥0) (_ : 0 < α) (_ : α < 1),
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas (k - 1) Γ),
      is_minimal_cone_link A →
      ∀ (q f : Point n → LinkSobolev A s),
        let z := fun p : Point n => p.1 • q p
        let hs₂ : 2 ≤ s := by
          by_contra h
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hsR : (s : ℝ) ≤ 1 := by
            have h' : s ≤ 1 := by omega
            exact_mod_cast h'
          linarith
        (∀ p ∈ cylinder n 1,
          lowerLinkJet A (Nat.zero_le s) (q p) ∈ exceptionalLinkRange A k) →
        ContDiffOn ℝ 2 q (cylinder n 1) →
        cylSup 1 q < ⊤ →
        (∀ p ∈ cylinder n 1,
          has_shifted_jacobi_value A k hs₂ (q p)
            (p.1 • translationOp k z p - ((k : ℝ) - 1) • q p - f p)) →
        cylHolder α 1 f < ⊤ →
        let R : ℝ := 1 / 2
        let B : Set (Vec n) := Metric.ball 0 R
        ∃ (Q : Point n → LinkSobolev A (s + 2))
          (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ p ∈ cylinder n R,
            agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
          (∀ p ∈ cylinder n R,
            agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
              (G p) (rCylGradient q p)) ∧
          (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
            (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z)) ∧
          (∀ (μ : ℝ) (v : LinkJetL2 A 0),
            v ∈ linkEigenJets A μ → v ∈ exceptionalLinkRange A k → v ≠ 0 →
            ∀ y ∈ B, ∃ b : ℝ,
              has_spine_value 1 (fun p => linkModeCoeff A (f p) v) y b ∧
              has_spine_value R (fun p => linkModeCoeff A (q p) v) y
                (b / ((k : ℝ) - 1 - μ))) ∧
          (∀ y ∈ B, has_spine_value R G y 0) ∧
          (∀ y ∈ B, has_spine_value R (rSqCylHessian q) y 0)

end

end Schauder
