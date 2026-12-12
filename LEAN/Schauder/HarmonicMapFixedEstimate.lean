import Schauder.LinkWeightedDerivatives

/-!
# Fixed-domain weighted estimate for the harmonic-map model

The angular bundle is the tangent bundle of the unit sphere in `Vec 3`.
The Sobolev norms record all covariant derivatives through the stated
order. Orthogonality to translations and rotations is imposed using
only the order-zero, angular `L²` inner product.
-/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal NNReal

noncomputable section

/-- The angular sphere of the map `x ↦ x / |x|`. -/
def hmSphere : Set (Vec 3) :=
  Metric.sphere 0 1

/-- Orthogonal projection to the tangent plane of the unit sphere.
Applied to a constant vector, it gives the corresponding translation mode. -/
def hmTangentProjection (θ : hmSphere) (c : Vec 3) : Vec 3 :=
  c - ⟪c, θ.val⟫_ℝ • θ.val

/-- The rotation mode `θ ↦ c × θ`, in ambient Euclidean coordinates. -/
def hmRotationMode (c : Vec 3) (θ : hmSphere) : Vec 3 :=
  WithLp.toLp 2 (![c 1 * θ.val 2 - c 2 * θ.val 1,
    c 2 * θ.val 0 - c 0 * θ.val 2,
    c 0 * θ.val 1 - c 1 * θ.val 0] : Fin 3 → ℝ)

/-- The chart coordinates of the iterated covariant derivative of an
angular tangent field. Project the differentiated value to the tangent
plane and use the induced Levi-Civita connection on each covariant slot. -/
def hmChartJet (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3) :
    (j : ℕ) → Vec 2 → (Fin j → Fin 2) → Vec 3
  | 0 => fun p _ => u (x p)
  | j + 1 => fun p I =>
      let i := I 0
      let J : Fin j → Fin 2 := fun a => I a.succ
      let du := chartPartial i (fun q => hmChartJet x u j q J) p
      hmTangentProjection (x p) du -
        ∑ a : Fin j, ∑ b : Fin 2,
          linkChristoffel x p i (J a) b •
            hmChartJet x u j p (Function.update J a b)

/-- A covariant jet component evaluated on the projected ambient frame
and multiplied by the square root of the chart volume density. -/
def hmWeightedJet (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (u : hmSphere → Vec 3) (t : LinkJetIndex P s) : Vec 2 → Vec 3 :=
  let i := t.2.1
  let x : Vec 2 → hmSphere := P.param i
  (P.integrationCell i).indicator (fun p =>
    Real.sqrt (Real.sqrt (linkChartMetric x p).det) •
      (∑ I : Fin t.1.val → Fin 2,
        (∏ a : Fin t.1.val, projectedChartCoeff x p (I a) (t.2.2 a)) •
          hmChartJet x u t.1.val p I))

/-- The angular Sobolev space before projection, realized as the
completion of the covariant jets of smooth tangent fields. -/
def hmTangentSobolevSubspace (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    Submodule ℝ (LinkJetL2 P s) :=
  (Submodule.span ℝ {v | ∃ u : hmSphere → Vec 3,
    (∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0) ∧
    (∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) ∧
    ∀ t : LinkJetIndex P s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p}).topologicalClosure

/-- The order-zero jets of the individual translation and rotation
families. Their linear span gives the full low-mode space. -/
def hmLowJets (P : LinkAtlas 2 hmSphere) : Set (LinkJetL2 P 0) :=
  {v | ∃ u : hmSphere → Vec 3,
    ((∃ c : Vec 3, u = fun θ => hmTangentProjection θ c) ∨
      (∃ c : Vec 3, u = hmRotationMode c)) ∧
    ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p}

/-- Read an order-`j` component already present in a Sobolev jet. -/
def hmJetComponent (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (u : LinkJetL2 P s) (j : ℕ) (hj : j ≤ s)
    (i : Fin P.count) (a : Fin j → Fin 3) :
    Lp (Vec 3) 2 (volume : Measure (Vec 2)) :=
  u ⟨⟨j, Nat.lt_succ_of_le hj⟩, (i, a)⟩

/-- Forget the angular derivative orders above `r`. -/
def hmLowerJet (P : LinkAtlas 2 hmSphere) {r s : ℕ} (hrs : r ≤ s) :
    LinkJetL2 P s →ₗ[ℝ] LinkJetL2 P r where
  toFun u := WithLp.toLp 2 (fun t : LinkJetIndex P r =>
    hmJetComponent P u t.1.val
      (le_trans (Nat.le_of_lt_succ t.1.isLt) hrs) t.2.1 t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tangent Sobolev subspace whose value jets belong to the angular
`L²` orthogonal complement of translations and rotations. -/
def hmHighSobolevSubspace (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    Submodule ℝ (LinkJetL2 P s) :=
  hmTangentSobolevSubspace P s ⊓
    ((Submodule.span ℝ (hmLowJets P))ᗮ).comap
      (hmLowerJet P (Nat.zero_le s))

/-- The projected angular Sobolev space `E_s`, with its inherited norm. -/
abbrev HmSobolev (P : LinkAtlas 2 hmSphere) (s : ℕ) :=
  ↥(hmHighSobolevSubspace P s)

/-- The graph of `𝔸_hm = -(Δ^∇ + I)` from `E_(s+2)` to `E_s`.
The Laplacian is the trace over the projected ambient Parseval frame.
Both sides carry the same chart weight. -/
def has_hm_angular_image (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (u : HmSobolev P (s + 2)) (v : HmSobolev P s) : Prop :=
  ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
    x ∈ P.integrationCell i →
      let u₀ := (hmJetComponent P u.val 0 (Nat.zero_le _) i Fin.elim0) x
      let v₀ := (hmJetComponent P v.val 0 (Nat.zero_le _) i Fin.elim0) x
      let lap := ∑ a : Fin 3,
        (hmJetComponent P u.val 2 (by omega) i (fun _ => a)) x
      v₀ = -lap - u₀

/-- The high-mode interior equation, written for `q = h/r` as
`r²(∂rr + Δy)q + 2r ∂r q - 𝔸_hm q = fH`. Its angular argument is an
`E_6` value agreeing with `q` in `E_4`. -/
def satisfies_hm_high_equation (P : LinkAtlas 2 hmSphere) {n : ℕ}
    (q fH : Point n → HmSobolev P 4) : Prop :=
  ∀ p ∈ cylinder n 1,
    ∃ u : HmSobolev P 6,
      hmLowerJet P (show 4 ≤ 6 by decide) u.val = (q p).val ∧
      has_hm_angular_image P (s := 4) u
        ((p.1 ^ 2) • degreeOneOp 1 q p - fH p)

/-- Proposition 6.9: the fixed-domain harmonic-map estimate and its
spine traces with `s = 4`.

The parameter `σ` is the fixed decay witness from Hypothesis 6.2 for
domain dimension `n + 3`, supplied before choosing `α` or the PDE data.
The geometric decay hypothesis is standing context, not a claim of this
declaration. The constant is uniform over sphere charts and PDE data,
and the high trace formula specifies the unique inverse value in `E_6`. -/
def proposition_6_9 (n : ℕ) (_hn : 1 ≤ n)
    (σ : ℝ) (_hσ₀ : 0 < σ) (_hσ₁ : σ < 1) : Prop :=
  ∀ (α : ℝ≥0) (_ : 0 < α) (_ : (α : ℝ) < σ),
    ∃ C : ℝ≥0,
      ∀ (P : LinkAtlas 2 hmSphere)
        (h fH : Point n → HmSobolev P 4)
        (A B f0 f1 : Point n → Vec 3),
        let q := fun p : Point n => p.1⁻¹ • h p
        satisfies_hm_high_equation P q fH →
        (∀ p ∈ cylinder n 1, translationOp 1 A p = p.1⁻¹ • f0 p) →
        (∀ p ∈ cylinder n 1, degreeOneOp 1 B p = (p.1 ^ 2)⁻¹ • f1 p) →
        ContDiffOn ℝ 2 q (cylinder n 1) →
        cylSup 1 q < ⊤ →
        ContDiffOn ℝ 2 A (cylinder n 1) →
        cylSup 1 A < ⊤ →
        ContDiffOn ℝ 2 B (cylinder n 1) →
        cylSup 1 B < ⊤ →
        let Y := cylHolder α 1 fH + cylHolder α 1 f0 + cylHolder α 1 f1
        Y < ⊤ →
        (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f0 y 0) →
        translation_weak 1 A f0 →
        degree_one_weak 1 B f1 →
        let R : ℝ := 1 / 2
        let halfBall : Set (Vec n) := Metric.ball 0 R
        let anchor := cylSup 1 h + cylSup 1 A + cylSup 1 (fun p => p.1 • B p)
        ∃ (Q : Point n → HmSobolev P 6)
          (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => HmSobolev P 5)),
          (∀ p ∈ cylinder n R,
            hmLowerJet P (show 4 ≤ 6 by decide) (Q p).val = (q p).val) ∧
          (∀ p ∈ cylinder n R, ∀ i : Fin (n + 1),
            hmLowerJet P (show 4 ≤ 5 by decide) (G p i).val =
              (rCylGradient q p i).val) ∧
          (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) +
            cylHolder α R (cylGradient A) + cylHolder α R (weightedHessian A) +
            cylHolder α R B + cylHolder α R (rCylGradient B) +
            cylHolder α R (rSqCylHessian B) ≤ (C : ℝ≥0∞) * (Y + anchor)) ∧
          (∃ t : Vec n → Vec 3,
            (∀ y ∈ halfBall, has_spine_value R A y (t y)) ∧
            ContDiffOn ℝ 1 t halfBall ∧
            ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ t) halfBall) ∧
          (∀ y ∈ halfBall, has_spine_value R (dirDeriv (radialDir n) A) y 0) ∧
          (∀ y ∈ halfBall, has_spine_value R (weightedHessian A) y 0) ∧
          (∀ y ∈ halfBall, has_spine_value 1 f1 y 0) ∧
          (∀ y ∈ halfBall, has_spine_value R (rCylGradient B) y 0) ∧
          (∀ y ∈ halfBall, has_spine_value R (rSqCylHessian B) y 0) ∧
          (∀ y ∈ halfBall, ∃ (a : HmSobolev P 6) (b : HmSobolev P 4),
            has_spine_value R Q y a ∧
            has_spine_value 1 fH y b ∧
            has_hm_angular_image P (s := 4) a (-b) ∧
            (∀ a' : HmSobolev P 6, has_hm_angular_image P (s := 4) a' (-b) → a' = a)) ∧
          (∀ y ∈ halfBall, has_spine_value R G y 0) ∧
          (∀ y ∈ halfBall, has_spine_value R (rSqCylHessian q) y 0)

end

end Schauder
