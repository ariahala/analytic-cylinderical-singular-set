import Schauder.Geometry.Link.Charts.LinkCharts

/-!
# An L² realization of the angular Sobolev scale

Record all covariant derivatives through order `s` in chartwise Euclidean
coordinates. Projected ambient coordinate vectors form a Parseval frame for
the tangent slots. The output already lies in the ambient Euclidean space.
Thus all components can be placed in ordinary vector-valued `L²` spaces.

Use the disjoint integration cells of the atlas and absorb the chart volume
density into the components before taking their `L²` norms.
-/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Coordinate `i` in the chart tangent basis of the tangent projection of
ambient coordinate vector `a`. Raising the covariant coordinate uses the
inverse induced metric. -/
def projectedChartCoeff (x : Vec l → Γ) (p : Vec l) (i : Fin l) (a : Fin d) : ℝ :=
  ∑ b : Fin l, (linkChartMetric x p)⁻¹ i b *
    ⟪linkChartVector x b p, (EuclideanSpace.single a 1 : Vec d)⟫_ℝ

/-- Evaluate the order-`j` covariant derivative on the tangent projections of
the ambient coordinate vectors specified by `a`. At order zero this returns
the value of the section. -/
def linkFrameJet (x : Vec l → Γ) (u : NormalSection Γ) (j : ℕ)
    (a : Fin j → Fin d) (p : Vec l) : Vec d :=
  ∑ I : Fin j → Fin l,
    (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) • linkChartJet x u j p I

/-- An index consists of a derivative order at most `s`, a chart, and one
ambient coordinate direction for each input slot of that derivative. -/
abbrev LinkJetIndex (A : LinkAtlas l Γ) (s : ℕ) :=
  (j : Fin (s + 1)) × (Fin A.count × (Fin j.val → Fin d))

/-- Hilbert direct sum of the chartwise `L²` component spaces. -/
abbrev LinkJetL2 (A : LinkAtlas l Γ) (s : ℕ) :=
  PiLp 2 (fun _ : LinkJetIndex A s =>
    Lp (Vec d) 2 (volume : Measure (Vec l)))

/-- One chart component of the Sobolev jet, extended by zero outside the
chart's integration cell. The square of its scalar weight is the chart
volume density. -/
def weightedJetComponent (A : LinkAtlas l Γ) {s : ℕ}
    (u : SmoothNormalSection A) (t : LinkJetIndex A s) : Vec l → Vec d :=
  let i := t.2.1
  let x : Vec l → Γ := A.param i
  (A.integrationCell i).indicator (fun p =>
    Real.sqrt (Real.sqrt (linkChartMetric x p).det) •
      linkFrameJet x u.val t.1.val t.2.2 p)

/-- `L²` jets represented by a single smooth normal section in every order
and chart. Equality is almost everywhere in the parameter Lebesgue measure;
no representative is chosen for an equivalence class. -/
def smoothLinkJets (A : LinkAtlas l Γ) (s : ℕ) : Set (LinkJetL2 A s) :=
  {v | ∃ u : SmoothNormalSection A, ∀ t : LinkJetIndex A s,
    ∀ᵐ p ∂(volume : Measure (Vec l)), (v t) p = weightedJetComponent A u t p}

/-- Angular `H^s` as the closed linear span of smooth normal-section jets
in the finite Hilbert sum of their weighted `L²` components. -/
def linkSobolevSubspace (A : LinkAtlas l Γ) (s : ℕ) :
    Submodule ℝ (LinkJetL2 A s) :=
  (Submodule.span ℝ (smoothLinkJets A s)).topologicalClosure

/-- Sobolev space of normal sections with the norm inherited from the
chartwise Hilbert sum, including all derivative orders from zero to `s`. -/
abbrev LinkSobolev (A : LinkAtlas l Γ) (s : ℕ) :=
  ↥(linkSobolevSubspace A s)

end

end Schauder
