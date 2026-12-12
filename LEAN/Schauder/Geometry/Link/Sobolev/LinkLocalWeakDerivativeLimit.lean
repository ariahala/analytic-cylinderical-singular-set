import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Analysis.Sobolev.GraphStep.Basic

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- A limit of ordinary derivatives in local L² vanishes when the corresponding
functions converge to zero in local L². -/
theorem eq_zero_of_local_L2_fderiv_limit {l d : ℕ} (U : Opens (Vec l))
    (f : ℕ → Vec l → Vec d)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (hvalue : ∀ n, MemLp (f n) 2 ((volume : Measure (Vec l)).restrict U))
    (hderiv : ∀ n, MemLp (fderiv ℝ (f n)) 2 ((volume : Measure (Vec l)).restrict U))
    (G : Lp (Vec l →L[ℝ] Vec d) 2 ((volume : Measure (Vec l)).restrict U))
    (hvalueLim : Tendsto (fun n => (hvalue n).toLp (f n)) atTop (𝓝 0))
    (hderivLim : Tendsto (fun n => (hderiv n).toLp (fderiv ℝ (f n))) atTop (𝓝 G)) :
    G = 0 := by
  let μ := (volume : Measure (Vec l)).restrict U
  let X := Lp (Vec d) 2 μ
  let Y := Lp (Vec l →L[ℝ] Vec d) 2 μ
  let base : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let S := TauCeti.weakDerivStepSubmodule volume U 2 base
  let J (n : ℕ) : WithLp 2 (X × Y) :=
    WithLp.toLp 2 ((hvalue n).toLp (f n), (hderiv n).toLp (fderiv ℝ (f n)))
  let z : WithLp 2 (X × Y) := WithLp.toLp 2 ((0 : X), G)
  have hmem (n : ℕ) : J n ∈ S := by
    apply (TauCeti.mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn base (J n)).2
    change TauCeti.HasWeakFDerivOn volume U
      ((hvalue n).toLp (f n)) ((hderiv n).toLp (fderiv ℝ (f n)))
    exact (((hf n).hasWeakFDerivOn_fderiv).congr_ae
      ((hvalue n).coeFn_toLp.symm)).congr_ae_deriv ((hderiv n).coeFn_toLp.symm)
  have hlim : Tendsto J atTop (𝓝 z) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous.tendsto
      ((0 : X), G)).comp (hvalueLim.prodMk_nhds hderivLim)
  have hz : z ∈ S := S.isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  let w : TauCeti.WeakDerivStep volume U 2 base := ⟨z, hz⟩
  have hw : w = 0 := by
    apply TauCeti.WeakDerivStep.ext
    rw [TauCeti.WeakDerivStep.prev_zero]
    rfl
  have hG := congrArg (fun q : TauCeti.WeakDerivStep volume U 2 base =>
    WithLp.snd q.val) hw
  exact hG

end Schauder
