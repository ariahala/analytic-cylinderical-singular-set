import Schauder.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartLinear
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderChartProduct
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-! # Localized Sobolev lifts of analytic chart Gram fields -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace InnerProductSpace NNReal Topology

variable {l d n m : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Evaluation of a chart field sends its parameter derivative to the
parameter derivative of the represented pointwise family. -/
theorem fderiv_holderChartFamily_eval {U : Set P} (hU : IsOpen U)
    (F : P → CkHolderSpaceOn m α Ω (Vec d)) (hF : AnalyticOnNhd ℝ F U)
    (f : P → Vec l → Vec d) (heq : ∀ b ∈ U, ∀ x : Ω, F b x = f b x)
    {b : P} (hb : b ∈ U) (x : Ω) (t : P) :
    (fderiv ℝ F b t) x = fderiv ℝ (fun a => f a x) b t := by
  let L : CkHolderSpaceOn m α Ω (Vec d) →L[ℝ] Vec d := chartHolderEvalL x
  have hd := L.hasFDerivAt.comp b (hF b hb).differentiableAt.hasFDerivAt
  have hEq : (fun a => f a x) =ᶠ[𝓝 b] L ∘ F := by
    filter_upwards [hU.mem_nhds hb] with a ha
    exact (heq a ha x).symm.trans (chartHolderEvalL_apply x (F a)).symm
  have hdiff := (hd.congr_of_eventuallyEq hEq).fderiv
  rw [hdiff, ContinuousLinearMap.comp_apply, show L = chartHolderEvalL x from rfl, chartHolderEvalL_apply]

/-- A chart cutoff lifts differences of analytic Gram fields to analytic
Sobolev matrix entries. On the chart, the lifted entries represent the
cutoff times the difference from the reference Gram matrix. -/
theorem exists_cutoffSobolevGramIncrement_of_analytic_Holder_frame
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) {U : Set P} (b₀ : P)
    (W : P → Fin n → CkHolderSpaceOn m α Ω (Vec d)) (hW : AnalyticOnNhd ℝ W U)
    (T : CkHolderSpaceOn m α Ω ℝ →L[ℝ] H^{(m : ℝ)}(Vec l)) (χ : Vec l → ℝ)
    (hT : ∀ f, BesselPotentialSpace.inclusionLp (Nat.cast_nonneg m) (T f) =ᵐ[volume]
      fun x => ((χ x • f.extend x : ℝ) : ℂ))
    (v : P → Fin n → Vec l → Vec d)
    (hrep : ∀ b ∈ insert b₀ U, ∀ i (x : Ω), W b i x = v b i x) :
    ∃ G : P → Fin n → Fin n → H^{(m : ℝ)}(Vec l), G b₀ = 0 ∧ AnalyticOnNhd ℝ G U ∧
      ∀ b ∈ U, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict Ω, ∀ i j,
        BesselPotentialSpace.inclusionLp (Nat.cast_nonneg m) (G b i j) x =
          ((χ x * ((Matrix.gram ℝ (fun a => v b a x)) i j -
            (Matrix.gram ℝ (fun a => v b₀ a x)) i j) : ℝ) : ℂ) := by
  let B := holderChartBilinearL (k := m) (innerSL ℝ (E := Vec d)) hconv hα
  let w (b : P) (i j : Fin n) := B (W b i) (W b j)
  let G (b : P) (i j : Fin n) := T (w b i j - w b₀ i j)
  refine ⟨G, by ext i j; simp [G], ?_, ?_⟩
  · intro b hb
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    have hw : AnalyticAt ℝ (fun a => w a i j) b :=
      (B.analyticAt_bilinear (W b i,W b j)).comp₂
        ((analyticAt_pi_iff.mp (hW b hb)) i) ((analyticAt_pi_iff.mp (hW b hb)) j)
    exact (T.analyticAt _).comp (hw.sub analyticAt_const)
  · intro b hb
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    filter_upwards [ae_restrict_of_ae (hT (w b i j - w b₀ i j)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    let x' : Ω := ⟨x,hxΩ⟩
    change BesselPotentialSpace.inclusionLp (Nat.cast_nonneg m) (G b i j) x =
      ((χ x * (inner ℝ (v b i x) (v b j x) - inner ℝ (v b₀ i x) (v b₀ j x)) : ℝ) : ℂ)
    dsimp only [G]
    rw [hx,show (w b i j - w b₀ i j).extend x = (w b i j - w b₀ i j) x'
      from (w b i j - w b₀ i j).extend_apply x']
    rw [← chartHolderEvalL_apply, map_sub, chartHolderEvalL_apply, chartHolderEvalL_apply]
    simp only [w,B,holderChartBilinearL_apply,smul_eq_mul]
    rw [hrep b (mem_insert_of_mem _ hb) i x',hrep b (mem_insert_of_mem _ hb) j x',
      hrep b₀ (mem_insert _ _) i x',hrep b₀ (mem_insert _ _) j x']
    rfl

end Schauder.Analyticity
