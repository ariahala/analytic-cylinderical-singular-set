import Schauder.Geometry.Link.Charts.LinkGeometry

/-!
# Chart formulas for the angular Sobolev norm

In a smooth regular parametrization `x` of the link, compute the covariant
derivatives of a smooth normal section and their squared norms times the
Riemannian volume density. The formulas are local: ambient representatives
of chart maps are only used at interior points of their parameter domains.

Here `l` is the dimension of the link and `d` is the ambient Euclidean
dimension. Tensor indices in this file refer to the coordinate frame of
the parametrization, which need not be orthonormal.

For a finite atlas, integrate each chart density only over the points not
already covered by earlier charts. This gives the global squared Sobolev
norm on smooth sections without double-counting chart overlaps.
-/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Partial derivative in a Euclidean chart coordinate. -/
def chartPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin l) (v : Vec l → F) (p : Vec l) : F :=
  fderiv ℝ v p (EuclideanSpace.single i 1)

/-- Coordinate tangent vector of the parametrization. -/
def linkChartVector (x : Vec l → Γ) (i : Fin l) (p : Vec l) : Vec d :=
  chartPartial i (fun q => (x q).val) p

/-- Matrix of the induced Riemannian metric in the chart coordinates. -/
def linkChartMetric (x : Vec l → Γ) (p : Vec l) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j => ⟪linkChartVector x i p, linkChartVector x j p⟫_ℝ

/-- Christoffel coefficient with lower indices `i,j` and upper index `a`.
At a regular chart point this extracts the `a`-th tangent component of
the ambient derivative of coordinate vector `j` in direction `i`. -/
def linkChristoffel (x : Vec l → Γ) (p : Vec l) (i j a : Fin l) : ℝ :=
  ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b *
    ⟪chartPartial i (linkChartVector x j) p, linkChartVector x b p⟫_ℝ

/-- Coordinate components of the iterated covariant derivatives of a smooth
normal section in a regular link chart. The first slot of the successor
tensor is the differentiation direction. Components are returned in the
ambient space so that their coordinate derivatives can be taken directly. -/
def linkChartJet (x : Vec l → Γ) (u : NormalSection Γ) :
    (j : ℕ) → Vec l → (Fin j → Fin l) → Vec d
  | 0 => fun p _ => (u (x p)).val
  | j + 1 => fun p I =>
      let i := I 0
      let J : Fin j → Fin l := fun b => I b.succ
      let dv := chartPartial i (fun q => linkChartJet x u j q J) p
      let normal := (sphericalNormalFiber Γ (x p)).orthogonalProjectionOnto dv
      normal.val -
        ∑ b : Fin j, ∑ a : Fin l,
          linkChristoffel x p i (J b) a •
            linkChartJet x u j p (Function.update J b a)

/-- Local density of the `j`-th term in the squared angular Sobolev norm.
Each pair of covariant slots is contracted with the inverse chart metric.
The last factor converts parameter Lebesgue measure to link volume. -/
def linkChartJetDensity (x : Vec l → Γ) (u : NormalSection Γ)
    (j : ℕ) (p : Vec l) : ℝ :=
  let g := linkChartMetric x p
  let v := linkChartJet x u j p
  (∑ I : Fin j → Fin l, ∑ J : Fin j → Fin l,
    (∏ b : Fin j, g⁻¹ (I b) (J b)) * ⟪v I, v J⟫_ℝ) *
    Real.sqrt g.det

/-- A finite cover of a compact link by regular smooth parametrizations.
The partial homeomorphisms run from parameter space to the embedded link.
Their ambient coordinate maps are required to be smooth only on their
open sources, where their differentials must be injective. -/
structure LinkAtlas (l : ℕ) {d : ℕ} (Γ : Set (Vec d)) where
  count : ℕ
  param : Fin count → OpenPartialHomeomorph (Vec l) Γ
  compact_link : IsCompact Γ
  covers : ∀ θ : Γ, ∃ i : Fin count, θ ∈ (param i).target
  smooth_param : ∀ (i : Fin count) (a : ℕ),
    ContDiffOn ℝ a (fun p : Vec l => ((param i) p).val) (param i).source
  regular_param : ∀ (i : Fin count) (p : Vec l), p ∈ (param i).source →
    Function.Injective (fderiv ℝ (fun q : Vec l => ((param i) q).val) p)

/-- Parameter points assigned to chart `i`: the source points whose images
do not belong to the target of any earlier chart. -/
def LinkAtlas.integrationCell (A : LinkAtlas l Γ) (i : Fin A.count) :
    Set (Vec l) :=
  {p | p ∈ (A.param i).source ∧
    ∀ h : Fin A.count, h < i → (A.param i) p ∉ (A.param h).target}

/-- Normal sections whose ambient components are smooth in every link chart. -/
def SmoothNormalSection (A : LinkAtlas l Γ) :=
  {u : NormalSection Γ // ∀ (i : Fin A.count) (a : ℕ),
    ContDiffOn ℝ a (fun p : Vec l => (u ((A.param i) p)).val)
      (A.param i).source}

/-- Squared angular Sobolev norm on smooth normal sections. The outer sum
includes orders zero through `s`; at order zero the integral is precisely
the squared `L²` norm of the section. -/
def linkSobolevNormSq (A : LinkAtlas l Γ) (s : ℕ) (u : SmoothNormalSection A) :
    ℝ :=
  ∑ j ∈ Finset.range (s + 1), ∑ i : Fin A.count,
    ∫ p in A.integrationCell i, linkChartJetDensity (A.param i) u.val j p

end

end Schauder
