import Mathlib

/-!
# Weighted Schauder estimates

The positive cylinder has coordinates `(r, y)`. Functions are represented
by ambient functions, but the hypotheses inspect their values and derivatives
only on the open cylinder. Spine values are limits, not evaluations of
these ambient functions at arbitrarily assigned boundary values.
-/

namespace Schauder

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-- Euclidean space with its Euclidean norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Ambient coordinates for the cylinder with `n` tangential variables. -/
abbrev Point (n : ℕ) := ℝ × Vec n

/-- The open positive cylinder of radius `R`. -/
def cylinder (n : ℕ) (R : ℝ) : Set (Point n) :=
  Set.Ioo 0 R ×ˢ Metric.ball 0 R

/-- Distance used in the manuscript's joint Hölder seminorm. -/
def jointDist {n : ℕ} (p q : Point n) : ℝ :=
  |p.1 - q.1| + ‖p.2 - q.2‖

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Supremum of the pointwise norms, possibly infinite. -/
def cylSup (R : ℝ) (u : Point n → E) : ℝ≥0∞ :=
  ⨆ p : cylinder n R, ENNReal.ofReal ‖u p‖

/-- Supremum norm plus the two-point seminorm for the joint distance. -/
def cylHolder (α : ℝ≥0) (R : ℝ) (u : Point n → E) : ℝ≥0∞ :=
  cylSup R u +
    ⨆ p : cylinder n R, ⨆ q : cylinder n R, ⨆ (_ : p ≠ q),
      ENNReal.ofReal (‖u p - u q‖ / (jointDist (n := n) p.val q.val) ^ (α : ℝ))

/-- The radial coordinate direction. -/
def radialDir (n : ℕ) : Point n := (1, 0)

/-- A unit coordinate direction in the Euclidean ball. -/
def tangentDir {n : ℕ} (i : Fin n) : Point n :=
  (0, EuclideanSpace.single i 1)

/-- Directions ordered as the radial direction followed by the ball directions. -/
def coordDir (n : ℕ) : Fin (n + 1) → Point n :=
  Fin.cases (radialDir n) tangentDir

variable [NormedSpace ℝ E]

/-- Ambient directional derivative in a constant direction. -/
def dirDeriv (v : Point n) (u : Point n → E) (p : Point n) : E :=
  fderiv ℝ u p v

/-- Array of first derivatives, with the Euclidean sum-of-squares norm. -/
def cylGradient (u : Point n → E) (p : Point n) :
    PiLp 2 (fun _ : Fin (n + 1) => E) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) => dirDeriv (coordDir n i) u p)

/-- The array `r D²u`, with the sum-of-squares norm on both derivative indices. -/
def weightedHessian (u : Point n → E) (p : Point n) :
    PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => E)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) =>
    WithLp.toLp 2 (fun j : Fin (n + 1) =>
      p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u) p))

/-- Translation-mode operator on the positive half-cylinder. -/
def translationOp (k : ℕ) (u : Point n → E) (p : Point n) : E :=
  dirDeriv (radialDir n) (dirDeriv (radialDir n) u) p +
    (((k : ℝ) - 1) / p.1) • dirDeriv (radialDir n) u p +
    ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) p

/-- Open doubled unit cylinder, including the spine. -/
def doubledUnit (n : ℕ) : TopologicalSpace.Opens (Point n) :=
  ⟨Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1, isOpen_Ioo.prod Metric.isOpen_ball⟩

/-- Componentwise weak identity W₀. Even tests have compact support inside
the doubled cylinder, but need not vanish on the central slice. The integer
power on the right also represents the weight `r⁻¹` when `k = 1`. -/
def translation_weak {d : ℕ} (k : ℕ) (z f : Point n → Vec d) : Prop :=
  ∀ φ : TestFunction (doubledUnit n) ℝ ⊤,
    (∀ p : Point n, φ (-p.1, p.2) = φ p) →
    ∀ a : Fin d,
      (∫ p in cylinder n 1,
        z p a * translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1)) =
      ∫ p in cylinder n 1, f p a * φ p * p.1 ^ ((k : ℤ) - 2)

/-- Joint interior limit at the spine point `(0, y)` of the cylinder. -/
def has_spine_value {F : Type*} [TopologicalSpace F] (R : ℝ)
    (u : Point n → F) (y : Vec n) (v : F) : Prop :=
  Tendsto u (nhdsWithin (0, y) (cylinder n R)) (𝓝 v)

/-- Proposition 4.2 (translation modes): interior weighted estimate,
`C¹,α` translation trace, prescribed radial derivative trace, and vanishing
trace of the weighted Hessian. -/
def proposition_4_2 : Prop :=
  ∀ (k n : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ n)
    (α : ℝ≥0) (_ : 0 < α) (_ : α < 1),
    ∃ C : ℝ≥0, ∀ (m : ℕ) (_ : 1 ≤ m) (z f : Point n → Vec (k + m)),
      ContDiffOn ℝ 2 z (cylinder n 1) →
      cylSup 1 z < ⊤ →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, translationOp k z p = p.1⁻¹ • f p) →
      translation_weak k z f →
      let R : ℝ := 1 / 2
      let B : Set (Vec n) := Metric.ball 0 R
      (cylHolder α R (cylGradient z) + cylHolder α R (weightedHessian z) ≤
        (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z)) ∧
      (∃ t : Vec n → Vec (k + m),
        (∀ y ∈ B, has_spine_value R z y (t y)) ∧
        ContDiffOn ℝ 1 t B ∧
        ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ t) B) ∧
      (∀ y ∈ B, ∃ b : Vec (k + m),
        has_spine_value 1 f y b ∧
        has_spine_value R (dirDeriv (radialDir n) z) y
          ((((k : ℝ) - 1)⁻¹) • b)) ∧
      (∀ y ∈ B, has_spine_value R (weightedHessian z) y 0)

/-- Remark 8.2 (translation modes in effective radial dimension one):
if the forcing has zero trace on the unit ball, the translation estimate
holds and the radial derivative and weighted Hessian have zero trace
on the half-ball. The translation trace there is `C¹,α`. -/
def remark_8_2 : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (α : ℝ≥0) (_ : 0 < α) (_ : α < 1),
    ∃ C : ℝ≥0, ∀ (m : ℕ) (_ : 1 ≤ m) (z f : Point n → Vec (1 + m)),
      ContDiffOn ℝ 2 z (cylinder n 1) →
      cylSup 1 z < ⊤ →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, translationOp 1 z p = p.1⁻¹ • f p) →
      translation_weak 1 z f →
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0) →
      let R : ℝ := 1 / 2
      let B : Set (Vec n) := Metric.ball 0 R
      (cylHolder α R (cylGradient z) + cylHolder α R (weightedHessian z) ≤
        (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z)) ∧
      (∃ t : Vec n → Vec (1 + m),
        (∀ y ∈ B, has_spine_value R z y (t y)) ∧
        ContDiffOn ℝ 1 t B ∧
        ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ t) B) ∧
      (∀ y ∈ B, has_spine_value R (dirDeriv (radialDir n) z) y 0) ∧
      (∀ y ∈ B, has_spine_value R (weightedHessian z) y 0)

/-- Degree-one operator on the positive cylinder, with radial drift `(k+1)/r`. -/
def degreeOneOp (k : ℕ) (u : Point n → E) (p : Point n) : E :=
  dirDeriv (radialDir n) (dirDeriv (radialDir n) u) p +
    (((k : ℝ) + 1) / p.1) • dirDeriv (radialDir n) u p +
    ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) p

/-- Degree-one weak identity W₁, tested on every scalar component against
even smooth tests compactly supported in the doubled unit cylinder. -/
def degree_one_weak (k : ℕ) (z f : Point n → E) : Prop :=
  ∀ φ : TestFunction (doubledUnit n) ℝ ⊤,
    (∀ p : Point n, φ (-p.1, p.2) = φ p) →
    ∀ L : E →L[ℝ] ℝ,
      (∫ p in cylinder n 1,
        L (z p) * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1)) =
      ∫ p in cylinder n 1, L (f p) * φ p * p.1 ^ ((k : ℤ) - 1)

/-- Proposition 4.3 (degree-one modes): the forcing has zero spine trace,
and the interior estimate controls `z`, `r Dz`, and `r² D²z` using the
weighted supremum of `r z`. Both weighted derivatives have zero trace. -/
def proposition_4_3 : Prop :=
  ∀ (k n : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ n)
    (α : ℝ≥0) (_ : 0 < α) (_ : α < 1),
    ∃ C : ℝ≥0, ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (z f : Point n → V),
      ContDiffOn ℝ 2 z (cylinder n 1) →
      cylSup 1 z < ⊤ →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
      degree_one_weak k z f →
      let R : ℝ := 1 / 2
      let B : Set (Vec n) := Metric.ball 0 R
      let rDz := fun p : Point n => p.1 • cylGradient z p
      let rSqHess := fun p : Point n => p.1 • weightedHessian z p
      (∀ y ∈ B, has_spine_value 1 f y 0) ∧
      (cylHolder α R z + cylHolder α R rDz + cylHolder α R rSqHess ≤
        (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 (fun p : Point n => p.1 • z p))) ∧
      (∀ y ∈ B, has_spine_value R rDz y 0) ∧
      (∀ y ∈ B, has_spine_value R rSqHess y 0)

end

end Schauder
