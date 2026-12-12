import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderJetLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothSequenceJets

/-! # A compatible global Hölder height for a Cauchy sequence of smooth heights -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 650000 in
private theorem tendsto_height_value_of_tendsto_zero_jet
    {Ω : TopologicalSpace.Opens (Vec l)} (W : ℕ → CkHolderSpaceOn 2 α Ω (Vec d))
    (V : CkHolderSpaceOn 2 α Ω (Vec d))
    (h : Tendsto (fun n => (W n).iteratedFDeriv 0) atTop (𝓝 (V.iteratedFDeriv 0))) (p : Ω) :
    Tendsto (fun n => W n p) atTop (𝓝 (V p)) := by
  let E : (Vec l [×0]→L[ℝ] Vec d) → Vec d := continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d)
  have hE : Continuous E := (continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d)).continuous
  have hpoint : Tendsto (fun n => (W n).iteratedFDeriv 0 p) atTop (𝓝 (V.iteratedFDeriv 0 p)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h).tendsto_at p
  have hEval (Y : CkHolderSpaceOn 2 α Ω (Vec d)) : E (Y.iteratedFDeriv 0 p) = Y p := rfl
  have hcomp : Tendsto (fun n => E ((W n).iteratedFDeriv 0 p)) atTop
      (𝓝 (E (V.iteratedFDeriv 0 p))) := (hE.tendsto (V.iteratedFDeriv 0 p)).comp hpoint
  simpa only [hEval] using hcomp

set_option maxHeartbeats 850000 in
/-- A uniformly bounded sequence of smooth compatible heights that is Cauchy
in angular `L²` admits one compatible `C^{2,α}` limit. The bounded-continuous
jets converge in every enlarged height chart. -/
theorem AnnularChartCover.exists_holderHeight_of_cauchySeq_smoothLinkSobolev_zero
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (U : ℕ → SmoothNormalSection A) (B : ℝ≥0)
    (hB : ∀ n, ‖smoothLinkHolderHeight C hα₁ (U n)‖ ≤ B)
    (hL₂ : CauchySeq fun n => smoothLinkSobolev A hsphere 0 (U n)) :
    ∃ V : linkNormalHolderHeightSpace C α, ‖V‖ ≤ 4 * (B : ℝ) ∧
      ∀ (j : Fin C.count) (i : Fin 3),
        Tendsto (fun n => ((smoothLinkHolderHeight C hα₁ (U n)).val j).iteratedFDeriv i)
          atTop (𝓝 ((V.val j).iteratedFDeriv i)) := by
  let W (n : ℕ) := smoothLinkHolderHeight C hα₁ (U n)
  have hcharts (j : Fin C.count) :
      ∃ V : CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d), ‖V‖ ≤ 4 * (B : ℝ) ∧
        ∀ i : Fin 3, Tendsto (fun n => ((W n).val j).iteratedFDeriv i) atTop (𝓝 (V.iteratedFDeriv i)) := by
    have hb (n : ℕ) : ‖(W n).val j‖ ≤ B := (norm_le_pi_norm (W n).val j).trans (hB n)
    have hc (i : Fin 3) : CauchySeq fun n => ((W n).val j).iteratedFDeriv i :=
      C.cauchySeq_iteratedFDeriv_smoothLinkHolderHeight hsphere hα₀ hα₁ U hB hL₂ j i
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 2 = 4 by norm_num] using
      exists_holderHeight_of_cauchySeq_iteratedFDeriv (fun n => (W n).val j) B hb hc
  choose V hV hLim using hcharts
  have hEval (j : Fin C.count) (p : C.heightChartOpens j) :
      Tendsto (fun n => (W n).val j p) atTop (𝓝 (V j p)) :=
    tendsto_height_value_of_tendsto_zero_jet (fun n => (W n).val j) (V j) (hLim j 0) p
  have hcompatible : V ∈ linkNormalHolderHeightSpace C α := by
    change (∀ j (p : C.heightChartOpens j), V j p ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
      ∀ j (p : C.heightChartOpens j) k (q : C.heightChartOpens k),
        A.param (C.index j) p = A.param (C.index k) q → V j p = V k q
    constructor
    · intro j p
      have hclosed := (sphericalNormalFiber Γ (A.param (C.index j) p)).isClosed_of_finiteDimensional
      refine hclosed.mem_of_tendsto (hEval j p) (Eventually.of_forall fun n => ?_)
      change (smoothLinkHolderHeight C hα₁ (U n)).val j p ∈ _
      rw [smoothLinkHolderHeight_apply]
      exact ((U n).val (A.param (C.index j) p)).property
    · intro j p k q hpq
      refine tendsto_nhds_unique_of_eventuallyEq (hEval j p) (hEval k q)
        (Eventually.of_forall fun n => ?_)
      change (smoothLinkHolderHeight C hα₁ (U n)).val j p =
        (smoothLinkHolderHeight C hα₁ (U n)).val k q
      rw [smoothLinkHolderHeight_apply, smoothLinkHolderHeight_apply, hpq]
  let Vglobal : linkNormalHolderHeightSpace C α := ⟨V, hcompatible⟩
  refine ⟨Vglobal, ?_, hLim⟩
  change ‖V‖ ≤ _
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hV

end Schauder.Analyticity
