import Schauder.ExceptionalEstimate

/-!
# Fixed-domain weighted estimate for the minimal-cone model

The cone derivative slots split into the radial and cylinder directions
and the rescaled link directions. The angular tensor blocks use the link
connection in their covariant slots and the normal connection in their
values. Their norms are combined by the Hilbert sum over the blocks.
-/

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- Coordinate evaluation of a normal-valued covariant tensor on the link. -/
def linkTensorChartValue (x : Vec l → Γ) {b : ℕ}
    (T : NormalTensorSection Γ b) (p : Vec l) (I : Fin b → Fin l) : Vec d :=
  (T (x p) (fun a =>
    (linkTangentFiber Γ (x p)).orthogonalProjectionOnto
      (linkChartVector x (I a) p))).val

/-- The `j`-th covariant derivative of a rank-`b` link tensor in chart
coordinates. New differentiation slots are placed before the existing slots. -/
def linkTensorChartJet (x : Vec l → Γ) {b : ℕ}
    (T : NormalTensorSection Γ b) :
    (j : ℕ) → Vec l → (Fin (b + j) → Fin l) → Vec d
  | 0 => fun p I => linkTensorChartValue x T p I
  | j + 1 => fun p I =>
      let i := I 0
      let J : Fin (b + j) → Fin l := fun a => I a.succ
      let dv := chartPartial i (fun q => linkTensorChartJet x T j q J) p
      ((sphericalNormalFiber Γ (x p)).orthogonalProjectionOnto dv).val -
        ∑ a : Fin (b + j), ∑ c : Fin l,
          linkChristoffel x p i (J a) c •
            linkTensorChartJet x T j p (Function.update J a c)

/-- Indices for angular tensor jets: derivative order, chart, and one
projected ambient direction per covariant slot. -/
abbrev LinkTensorJetIndex (A : LinkAtlas l Γ) (b s : ℕ) :=
  (j : Fin (s + 1)) × (Fin A.count × (Fin (b + j.val) → Fin d))

/-- The Hilbert sum of the chartwise `L²` components of angular tensor jets. -/
abbrev LinkTensorJetL2 (A : LinkAtlas l Γ) (b s : ℕ) :=
  PiLp 2 (fun _ : LinkTensorJetIndex A b s =>
    Lp (Vec d) 2 (volume : Measure (Vec l)))

/-- A chart component of a tensor jet in the projected ambient frame.
The scalar weight has square equal to the chart volume density. -/
def weightedLinkTensorJet (A : LinkAtlas l Γ) {b s : ℕ}
    (T : NormalTensorSection Γ b) (t : LinkTensorJetIndex A b s) : Vec l → Vec d :=
  let i := t.2.1
  let x : Vec l → Γ := A.param i
  (A.integrationCell i).indicator (fun p =>
    Real.sqrt (Real.sqrt (linkChartMetric x p).det) •
      (∑ I : Fin (b + t.1.val) → Fin l,
        (∏ a : Fin (b + t.1.val), projectedChartCoeff x p (I a) (t.2.2 a)) •
          linkTensorChartJet x T t.1.val p I))

/-- Angular tensor `H^s`, realized by completing the smooth covariant jets
in the chartwise Hilbert sum. Smoothness is tested in chart coordinates. -/
def linkTensorSobolevSubspace (A : LinkAtlas l Γ) (b s : ℕ) :
    Submodule ℝ (LinkTensorJetL2 A b s) :=
  (Submodule.span ℝ {v | ∃ T : NormalTensorSection Γ b,
    (∀ (i : Fin A.count) (a : ℕ) (I : Fin b → Fin l),
      ContDiffOn ℝ a (fun p => linkTensorChartValue (A.param i) T p I)
        (A.param i).source) ∧
    ∀ t : LinkTensorJetIndex A b s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedLinkTensorJet A T t p}).topologicalClosure

/-- Angular `H^s` of a covariant tensor with normal values. -/
abbrev LinkTensorSobolev (A : LinkAtlas l Γ) (b s : ℕ) :=
  ↥(linkTensorSobolevSubspace A b s)

/-- Read the order-zero component of an angular tensor Sobolev jet. -/
def linkTensorValueComponent (A : LinkAtlas l Γ) {b s : ℕ}
    (T : LinkTensorSobolev A b s) (i : Fin A.count) (a : Fin b → Fin d) :
    Lp (Vec d) 2 (volume : Measure (Vec l)) :=
  T.val ⟨⟨0, Nat.zero_lt_succ s⟩, (i, a)⟩

/-- The degree-one Euclidean target, with the angular `L²` inner product.
It is realized as the closed span of the modes with `μ = k - 1`. -/
def linkDegreeOneSubspace (A : LinkAtlas l Γ) (k : ℕ) :
    Submodule ℝ (LinkJetL2 A 0) :=
  (Submodule.span ℝ (linkEigenJets A ((k : ℝ) - 1))).topologicalClosure

/-- Membership in the high subspace is tested in angular `L²`, not with
the higher Sobolev inner product. -/
def is_high_link_section (A : LinkAtlas l Γ) (k : ℕ) {s : ℕ}
    (u : LinkSobolev A s) : Prop :=
  let v := lowerLinkJet A (Nat.zero_le s) u
  linkHighProjection A k v = v

/-- Identify the angular blocks of `∇𝒞 z` and `r ∇𝒞² z` in their angular
Sobolev spaces, where `q = z/r`. The mixed block is indexed by the cylinder
slot; its radial component is `∇Γ(z_r - q)` and its other components are
`∇Γ z_{yᵢ}`. The angular–angular block is `∇Γ² q + gΓ z_r`.
The equations compare order-zero values with the same chart weight on both
sides. They do not assume cylinder differentiability in a higher order. -/
def has_cone_angular_blocks (A : LinkAtlas l Γ) {s : ℕ} (hs : 2 ≤ s)
    (z q : Point n → LinkSobolev A s) (p : Point n)
    (U : LinkTensorSobolev A 1 s)
    (M : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : LinkTensorSobolev A 2 s) : Prop :=
  ∀ i : Fin A.count, ∀ᵐ x ∂(volume : Measure (Vec l)),
    ∀ _hx : x ∈ A.integrationCell i,
      let θ := (A.param i) x
      let dz := fun j : Fin (n + 1) => dirDeriv (coordDir n j) z p
      (∀ a : Fin 1 → Fin d,
        (linkTensorValueComponent A U i a) x =
          (linkJetComponent A (q p) 1 (by omega) i a) x) ∧
      (∀ (j : Fin (n + 1)) (a : Fin 1 → Fin d),
        (linkTensorValueComponent A (M j) i a) x =
          (linkJetComponent A (dz j) 1 (by omega) i a) x -
            (if j = 0 then (linkJetComponent A (q p) 1 (by omega) i a) x else 0)) ∧
      (∀ a : Fin 2 → Fin d,
        (linkTensorValueComponent A H i a) x =
          (linkJetComponent A (q p) 2 hs i a) x +
            ⟪(projectedTangentCoord θ (a 0)).val,
              (projectedTangentCoord θ (a 1)).val⟫_ℝ •
                (linkJetComponent A (dirDeriv (radialDir n) z p) 0
                  (Nat.zero_le s) i Fin.elim0) x)

/-- Proposition 2.10: the fixed-domain minimal-submanifold estimate.

The parameter `σS` is the fixed decay witness from Proposition 2.6 for
the given model cone and geometric class, supplied before choosing `α`
or the PDE data. The geometric decay result is standing context, not a
claim of this declaration. No ordering between `σS` and `αsp` is imposed.

For `q = zH/r`, the equation `ℒ_H zH = r⁻¹ fH` is written as
`-𝒥Γ q = r ℒ₀ zH - fH`. The pointwise `H^(s+2)` lift supplies the angular
regularity, and the Jacobi graph uses zero scalar shift.

The three high-mode terms use the quotient by `r`, the full conical
gradient, and the full conical Hessian multiplied by `r`. Both low-mode
weak identities are imposed on the unit cylinder. The estimate constant
is uniform over atlases of the fixed model link and over the PDE data. -/
def proposition_2_10 (k m : ℕ) (hk : 2 ≤ k) (_hm : 1 ≤ m)
    (Γ : Set (Vec (k + m))) (n : ℕ) (_hn : 1 ≤ n)
    (σS : ℝ) (_hσS₀ : 0 < σS) (_hσS₁ : σS < 1) : Prop :=
  ∀ (s : ℕ) (hs : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ))
    (α : ℝ≥0) (_ : 0 < α),
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas (k - 1) Γ),
      is_minimal_cone_link A →
      ∀ (αsp : ℝ), is_spectral_exponent A k αsp →
        (α : ℝ) < min σS αsp →
        ∀ (zH : Point n → LinkSobolev A s)
          (z0 : Point n → Vec (k + m))
          (z1 : Point n → ↥(linkDegreeOneSubspace A k))
          (fH : Point n → LinkSobolev A s)
          (f0 : Point n → Vec (k + m))
          (f1 : Point n → ↥(linkDegreeOneSubspace A k)),
          let q := fun p : Point n => p.1⁻¹ • zH p
          (∀ p ∈ cylinder n 1,
            is_high_link_section A k (zH p) ∧ is_high_link_section A k (fH p)) →
          ContDiffOn ℝ 2 q (cylinder n 1) →
          cylSup 1 q < ⊤ →
          ContDiffOn ℝ 2 z0 (cylinder n 1) →
          cylSup 1 z0 < ⊤ →
          ContDiffOn ℝ 2 z1 (cylinder n 1) →
          cylSup 1 z1 < ⊤ →
          (∀ p ∈ cylinder n 1, ∃ u : LinkSobolev A (s + 2),
            agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
            has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
              (p.1 • translationOp k zH p - fH p)) →
          (∀ p ∈ cylinder n 1, translationOp k z0 p = p.1⁻¹ • f0 p) →
          (∀ p ∈ cylinder n 1, degreeOneOp k z1 p = (p.1 ^ 2)⁻¹ • f1 p) →
          translation_weak k z0 f0 →
          degree_one_weak k z1 f1 →
          let Y := cylHolder α 1 fH + cylHolder α 1 f0 + cylHolder α 1 f1
          Y < ⊤ →
          let anchor := cylSup 1 zH + cylSup 1 z0 +
            cylSup 1 (fun p => p.1 • z1 p)
          let R : ℝ := 1 / 2
          let hs₂ : 2 ≤ s := by
            by_contra h
            have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hsR : (s : ℝ) ≤ 1 := by
              have hh : s ≤ 1 := by omega
              exact_mod_cast hh
            linarith
          ∃ (U : Point n → LinkTensorSobolev A 1 s)
            (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
            (H : Point n → LinkTensorSobolev A 2 s),
            (∀ p ∈ cylinder n R,
              has_cone_angular_blocks A hs₂ zH q p (U p) (M p) (H p)) ∧
            (let gradH := fun p => WithLp.toLp 2 (cylGradient zH p, U p)
             let hessH := fun p => WithLp.toLp 2
               (weightedHessian zH p,
                 WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))
             cylHolder α R q + cylHolder α R gradH + cylHolder α R hessH +
               cylHolder α R (cylGradient z0) +
               cylHolder α R (weightedHessian z0) +
               cylHolder α R z1 + cylHolder α R (rCylGradient z1) +
               cylHolder α R (rSqCylHessian z1) ≤ (C : ℝ≥0∞) * (Y + anchor))

end

end Schauder
