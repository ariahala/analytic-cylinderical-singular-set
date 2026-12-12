import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel

/-!
# The normalized analytic family of minimal links

Model-side conclusions of the manuscript's lemma `app:lem:analytic-link-family`.
The parameter is the actual angular L² eigenspace E₁. Normal heights of competing
minimal graphs need only be C².
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- C² spherical normal graphs with vanishing spherical mean curvature. In the
parametrization induced from each original chart, contract the spherical normal
projection of the ambient Hessian with the inverse induced metric. -/
def isC2MinimalLinkGraph (A : LinkAtlas l Γ) (v : NormalSection Γ) : Prop :=
  Topology.IsEmbedding (linkDirection v) ∧
    range (linkDirection v) ⊆ Metric.sphere (0 : Vec d) 1 ∧
    ∀ i : Fin A.count,
      ContDiffOn ℝ 2 (fun q => (v (A.param i q)).val) (A.param i).source ∧
      ∀ p ∈ (A.param i).source,
        let x : Vec l → range (linkDirection v) := fun q =>
          ⟨linkDirection v (A.param i q), A.param i q, rfl⟩
        let P := (sphericalNormalFiber (range (linkDirection v)) (x p)).orthogonalProjectionOnto
        Function.Injective (fderiv ℝ (fun q => (x q).val) p) ∧
          (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
            (P (chartPartial a (linkChartVector x b) p)).val) = 0

/-- One fixed C² neighbourhood of zero contains only the minimal graphs
represented exactly once by this chart. The compact chart subsets have interiors
covering the link, so uniform bounds through order two define a C² neighbourhood. -/
def locallyExhaustsMinimalLinks (chart : NormalizedLinkChart A k) : Prop :=
  ∃ (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < η ∧
    (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
    (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
    ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
      (∀ (i : Fin A.count) (j : ℕ), j ≤ 2 → ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ j (fun q => (v (A.param i q)).val) p‖ < η) →
      ∃! b : chart.domain, (chart.height b).val = v

/-- Real analyticity in the uniform norm of every angular jet on each closed
ball compactly contained in a link chart. All orders use the same parameter
domain. Controlling order j + 1 on a chart ball also controls the Hölder
seminorm of order j on smaller balls for every exponent strictly between 0 and 1. -/
def analyticLinkJets (chart : NormalizedLinkChart A k) : Prop :=
  ∀ (i : Fin A.count) (c : Vec l) (r : ℝ), 0 < r →
    Metric.closedBall c r ⊆ (A.param i).source → ∀ j : ℕ,
    ∃ F : ↥(linkDegreeOneSubspace A k) → BoundedContinuousFunction
        (Metric.closedBall c r) (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) (Vec d)),
      AnalyticOnNhd ℝ F chart.domain ∧
      ∀ (b : chart.domain) (p : Metric.closedBall c r),
        F b.val p = iteratedFDeriv ℝ j (fun q => ((chart.height b).val (A.param i q)).val) p.val

/-- The differential at zero of the whole height, in angular L², is the
inclusion of E₁. The map has the order-zero jets of the actual heights on the
open parameter domain. -/
def hasNormalizedLinkDerivative (chart : NormalizedLinkChart A k) : Prop :=
  ∃ W : ↥(linkDegreeOneSubspace A k) → LinkJetL2 A 0,
    (∀ (b : chart.domain) (t : LinkJetIndex A 0), ∀ᵐ p ∂(volume : Measure (Vec l)),
      (W b.val t) p = weightedJetComponent A (chart.height b) t p) ∧
    HasFDerivAt W (linkDegreeOneSubspace A k).subtypeL 0

/-- The normalized link chart is an analytic family exhausting the nearby
minimal links with first derivative I₁ at zero. -/
def IsAnalyticLinkFamily (chart : NormalizedLinkChart A k) : Prop :=
  analyticLinkJets chart ∧ hasNormalizedLinkDerivative chart ∧ locallyExhaustsMinimalLinks chart

end

end Schauder.Analyticity
