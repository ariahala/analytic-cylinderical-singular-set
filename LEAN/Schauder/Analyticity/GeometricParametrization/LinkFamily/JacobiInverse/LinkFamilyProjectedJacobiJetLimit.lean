import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2CurvatureLinearization
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyGraphChartTransition

/-! # Continuity of the shifted Jacobi value in the pointwise chart jets -/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff InnerProductSpace Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem chartPartial_chartPartial_eq_iteratedFDeriv_two_at
    {f : Vec l → Vec d} {p : Vec l} (hf : ContDiffAt ℝ 2 f p) (a b : Fin l) :
    chartPartial a (chartPartial b f) p = iteratedFDeriv ℝ 2 f p
      ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] := by
  rw [chartPartial_chartPartial_eq_fderiv_fderiv_apply hf]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

set_option maxHeartbeats 650000 in
/-- The two-jet formula for the shifted Jacobi operator preserves convergence
of values and of the first and second spatial derivatives at a chart point. -/
theorem tendsto_projectedNormalGraphCurvatureLinearizationOfJet
    (A : LinkAtlas l Γ) (i : Fin A.count) (p : (A.param i).source)
    (u : ℕ → NormalSection Γ) (v : NormalSection Γ)
    (hu : ∀ n, ContDiffAt ℝ 2 (fun x => (u n (A.param i x)).val) p.val)
    (hv : ContDiffAt ℝ 2 (fun x => (v (A.param i x)).val) p.val)
    (h₀ : Tendsto (fun n => (u n (A.param i p.val)).val) atTop (𝓝 ((v (A.param i p.val)).val)))
    (h₁ : Tendsto (fun n => iteratedFDeriv ℝ 1 (fun x => (u n (A.param i x)).val) p.val)
      atTop (𝓝 (iteratedFDeriv ℝ 1 (fun x => (v (A.param i x)).val) p.val)))
    (h₂ : Tendsto (fun n => iteratedFDeriv ℝ 2 (fun x => (u n (A.param i x)).val) p.val)
      atTop (𝓝 (iteratedFDeriv ℝ 2 (fun x => (v (A.param i x)).val) p.val))) :
    Tendsto (fun n => projectedNormalGraphCurvatureLinearizationOfJet A (u n) i p)
      atTop (𝓝 (projectedNormalGraphCurvatureLinearizationOfJet A v i p)) := by
  let f (n : ℕ) (x : Vec l) := (u n (A.param i x)).val
  let g (x : Vec l) := (v (A.param i x)).val
  let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
  have hFirst (a : Fin l) : Tendsto (fun n => chartPartial a (f n) p.val)
      atTop (𝓝 (chartPartial a g p.val)) := by
    have hc : Continuous (fun T : Vec l [×1]→L[ℝ] Vec d => T (fun _ => e a)) := by fun_prop
    simpa only [Function.comp_def, f, g, e, chartPartial, iteratedFDeriv_one_apply] using (hc.tendsto _).comp h₁
  have hSecond (a b : Fin l) : Tendsto (fun n => chartPartial a (chartPartial b (f n)) p.val)
      atTop (𝓝 (chartPartial a (chartPartial b g) p.val)) := by
    have hc : Continuous (fun T : Vec l [×2]→L[ℝ] Vec d => T ![e a, e b]) := by fun_prop
    have h := (hc.tendsto _).comp h₂
    change Tendsto (fun n => iteratedFDeriv ℝ 2 (f n) p.val ![e a, e b]) atTop
      (𝓝 (iteratedFDeriv ℝ 2 g p.val ![e a, e b])) at h
    have hf' (n : ℕ) := (chartPartial_chartPartial_eq_iteratedFDeriv_two_at (hu n) a b).symm
    have hg' := (chartPartial_chartPartial_eq_iteratedFDeriv_two_at hv a b).symm
    simpa only [f, g, e, hf', hg'] using h
  have hTrace : Tendsto (fun n => A.ambientHessianTrace i (f n) p.val)
      atTop (𝓝 (A.ambientHessianTrace i g p.val)) := by
    unfold LinkAtlas.ambientHessianTrace
    apply tendsto_finsetSum
    intro I _
    apply Tendsto.const_smul
    refine (hSecond (I 0) (I 1)).sub ?_
    apply tendsto_finsetSum
    intro a _
    exact (hFirst a).const_smul _
  let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
  have hPT : Tendsto (fun n => P (A.ambientHessianTrace i (f n) p.val))
      atTop (𝓝 (P (A.ambientHessianTrace i g p.val))) := (P.continuous.tendsto _).comp hTrace
  let B (a b : Fin d) := linkSecondFormFrame A i p a b
  have hPotential : Tendsto (fun n => ∑ a : Fin d, ∑ b : Fin d,
      ⟪B a b, f n p.val⟫_ℝ • B a b) atTop (𝓝 (∑ a : Fin d, ∑ b : Fin d,
      ⟪B a b, g p.val⟫_ℝ • B a b)) := by
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    have hc : Continuous (fun z : Vec d => ⟪B a b, z⟫_ℝ • B a b) := by fun_prop
    exact (hc.tendsto _).comp h₀
  exact (hPT.add (hPotential.const_smul (2 : ℝ))).add (h₀.const_smul (l : ℝ))

end Schauder.Analyticity
