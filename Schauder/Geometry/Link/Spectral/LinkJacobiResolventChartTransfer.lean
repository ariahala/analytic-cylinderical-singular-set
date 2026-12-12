import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartDifferential
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTesting

/-! Transfer of the smooth Jacobi expression to a local distributional pairing. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Evaluate the local Jacobi expression for the chart values of a smooth section. -/
theorem linkJacobiChartDistribution_eval_smooth
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (Ω : Opens (Vec l)) (hc : IsCompact (closure (Ω : Set (Vec l))))
    (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
    (shift κ : ℝ)
    {a : (Fin 2 → Fin l) → Vec l → ℝ}
    {b : Fin d → Fin l → Fin d → Vec l → ℝ}
    {c : Fin d → Fin d → Vec l → ℝ}
    (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
    (hz : ∀ j k, ContDiff ℝ ∞ (c j k))
    (U W Z : SmoothNormalSection A)
    (hZ : ∀ (k : Fin A.count) (p : (A.param k).source), (Z.val (A.param k p.val)).val =
      shift • (W.val (A.param k p.val)).val - linkJacobiAt A W k p)
    (j : Fin d) (φ : 𝓓(Ω, ℝ))
    (hpair : ∀ Y : SmoothNormalSection A,
      ⟪smoothLinkSobolev A hsphere 0 Y, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
        ∫ p in Ω, Real.sqrt (linkChartMetric (A.param i) p).det *
          ⟪(Y.val (A.param i p)).val, φ p • EuclideanSpace.single j 1⟫_ℝ)
    (hcoef : ∀ (V : SmoothNormalSection A)
      (_hV : ∀ (q : (A.param i).source), (V.val (A.param i q.val)).val =
        shift • (U.val (A.param i q.val)).val - linkJacobiAt A U i q)
      (p : Vec l) (_hp : p ∈ Ω),
      let f (q : Vec l) := (U.val (A.param i q)).val
      (∑ I : Fin 2 → Fin l, a I p * chartPartial (I 0) (chartPartial (I 1) f) p j) -
        (∑ q : Fin l, ∑ k : Fin d, b j q k p * chartPartial q f p k) -
        (∑ k : Fin d, c j k p * f p k) =
        Real.sqrt (linkChartMetric (A.param i) p).det * (κ * f p j - ((V.val (A.param i p)).val) j)) :
    linkJacobiChartDistribution ha hb hz
        (linkChartCoordDistribution Ω (fun p => (U.val (A.param i p)).val)) j φ =
      ((κ * ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
        ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 Z⟫_ℝ : ℝ) : ℂ) := by
  obtain ⟨V, hV⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift U
  let f (p : Vec l) := (U.val (A.param i p)).val
  have hf : ContDiffOn ℝ ∞ f Ω :=
    contDiffOn_infty.mpr fun m => (U.property i m).mono (subset_closure.trans hsource)
  have hdiff := linkJacobiChartDistribution_eq_ofFun_of_smooth ha hb hz j f hf _ (hcoef V (hV i))
  exact (congrArg (fun T : 𝓓'(Ω, ℂ) => T φ) hdiff).trans
    (integral_linkJacobi_smooth_chart_test A hsphere i Ω hc hsource shift κ U V W Z hV hZ j φ hpair)

end Schauder
