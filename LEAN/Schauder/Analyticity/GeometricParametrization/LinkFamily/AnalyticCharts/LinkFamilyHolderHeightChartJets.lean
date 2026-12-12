import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Analysis.Holder.OpenSet

/-!
# Hölder coordinate derivatives of a height on a convex chart

The value, coordinate differentials, and coordinate Hessians of a height
on a convex open chart can be extracted as bounded Hölder fields.
-/

namespace Schauder.Analyticity

open TauCeti TopologicalSpace
open scoped NNReal

noncomputable section

variable {l d : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}

private def holderDerivativeAtL {k : ℕ} (u : Fin k → Vec l) :
    CkHolderSpaceOn k α Ω (Vec d) →L[ℝ] HolderSpace α Ω (Vec d) :=
  (HolderSpace.compLeftL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec l) (Vec d) u)).comp
    CkHolderSpaceOn.iteratedFDerivHolderL

private theorem holderDerivativeAtL_apply {k : ℕ} (u : Fin k → Vec l)
    (V : CkHolderSpaceOn k α Ω (Vec d)) (q : Ω) :
    holderDerivativeAtL u V q = V.iteratedFDeriv (Fin.last k) q u := by
  simp only [holderDerivativeAtL, ContinuousLinearMap.comp_apply, HolderSpace.compLeftL_apply,
    CkHolderSpaceOn.iteratedFDerivHolderL_apply, CkHolderSpaceOn.coe_iteratedFDerivHolder,
    ContinuousMultilinearMap.apply_apply]

/-- Restriction of a chart height to its order-zero Hölder field. -/
def holderHeightChartValueL (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] HolderSpace α Ω (Vec d) :=
  (holderDerivativeAtL (0 : Fin 0 → Vec l)).comp
    ((CkHolderSpaceOn.inclusionSuccL (k := 0) hconv hα).comp
      (CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα))

@[simp]
theorem holderHeightChartValueL_apply (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (V : CkHolderSpaceOn 2 α Ω (Vec d)) (q : Ω) : holderHeightChartValueL hconv hα V q = V q := by
  simp only [holderHeightChartValueL, ContinuousLinearMap.comp_apply, holderDerivativeAtL_apply]
  have h (W : CkHolderSpaceOn 0 α Ω (Vec d)) : W.iteratedFDeriv (Fin.last 0) q 0 = W q := rfl
  rw [h, CkHolderSpaceOn.inclusionSuccL_apply, CkHolderSpaceOn.inclusionSuccL_apply]

/-- Extract the first coordinate derivative of a chart height. -/
def holderHeightChartPartialL (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (a : Fin l) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] HolderSpace α Ω (Vec d) :=
  (holderDerivativeAtL (fun _ : Fin 1 => EuclideanSpace.single a 1)).comp
    (CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα)

/-- On a chart, the extracted first field is the genuine coordinate derivative
of any ambient representative of the height. -/
theorem holderHeightChartPartialL_apply (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (a : Fin l) (V : CkHolderSpaceOn 2 α Ω (Vec d)) {g : Vec l → Vec d}
    (hg : ∀ q : Ω, g q = V q) (q : Ω) : holderHeightChartPartialL hconv hα a V q = chartPartial a g q := by
  let W := CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα V
  have hW (s : Ω) : g s = W s := (hg s).trans (CkHolderSpaceOn.inclusionSuccL_apply hconv hα V s).symm
  have h := W.iteratedFDeriv_eq hW (Fin.last 1) q
  simp only [holderHeightChartPartialL, ContinuousLinearMap.comp_apply, holderDerivativeAtL_apply]
  change W.iteratedFDeriv (Fin.last 1) q (fun _ => EuclideanSpace.single a 1) = chartPartial a g q
  simp only [← h, Fin.val_last, iteratedFDeriv_one_apply, chartPartial]

/-- Extract the second coordinate derivative of a chart height. -/
def holderHeightChartHessianL (a b : Fin l) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] HolderSpace α Ω (Vec d) :=
  holderDerivativeAtL ![EuclideanSpace.single a 1, EuclideanSpace.single b 1]

/-- On a chart, the extracted Hessian is the iterated coordinate derivative
of any ambient representative of the height. -/
theorem holderHeightChartHessianL_apply (a b : Fin l) (V : CkHolderSpaceOn 2 α Ω (Vec d))
    {g : Vec l → Vec d} (hg : ∀ q : Ω, g q = V q) (q : Ω) :
    holderHeightChartHessianL a b V q = chartPartial a (chartPartial b g) q := by
  have h := V.iteratedFDeriv_eq hg (Fin.last 2) q
  simp only [holderHeightChartHessianL, holderDerivativeAtL_apply, ← h, Fin.val_last,
    iteratedFDeriv_two_apply]
  let e (j : Fin l) : Vec l := EuclideanSpace.single j 1
  change fderiv ℝ (fderiv ℝ g) q (e a) (e b) = chartPartial a (chartPartial b g) q
  have hC : ContDiffAt ℝ 2 g q := (V.contDiffOn hg).contDiffAt (Ω.isOpen.mem_nhds q.2)
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q) q :=
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  let L : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d := ContinuousLinearMap.apply ℝ (Vec d) (e b)
  have hL : HasFDerivAt L L (fderiv ℝ g q) := L.hasFDerivAt
  have hPartial : HasFDerivAt (L ∘ fderiv ℝ g) (L.comp (fderiv ℝ (fderiv ℝ g) q)) q :=
    hL.comp (q : Vec l) hD
  change _ = fderiv ℝ (L ∘ fderiv ℝ g) q (e a)
  rw [hPartial.fderiv] <;> rfl

end

end Schauder.Analyticity
