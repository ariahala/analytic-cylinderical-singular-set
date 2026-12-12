import Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartCoefficients
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth
import Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery

/-! The shifted Jacobi operator acts on the smooth normal core. -/

namespace Schauder

open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkSecondFormFrame_mem_normal (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : (A.param i).source) (a b : Fin d) :
    linkSecondFormFrame A i p a b ∈ sphericalNormalFiber Γ ((A.param i) p.val) := by
  let N := sphericalNormalFiber Γ ((A.param i) p.val)
  unfold linkSecondFormFrame
  apply N.sum_mem
  intro h _
  apply N.sum_mem
  intro j _
  exact N.smul_mem _ (N.orthogonalProjectionOnto _).property

private theorem linkJacobiAt_mem_normal (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) (i : Fin A.count) (p : (A.param i).source) :
    linkJacobiAt A u i p ∈ sphericalNormalFiber Γ ((A.param i) p.val) := by
  let N := sphericalNormalFiber Γ ((A.param i) p.val)
  unfold linkJacobiAt
  apply N.add_mem
  · rw [A.linkNormalLaplacianAt_trace]
    apply N.sum_mem
    intro I _
    exact N.smul_mem _ (linkChartJet_mem_sphericalNormalFiber (A.param i) u.val p.val 2 I)
  · apply N.sum_mem
    intro a _
    apply N.sum_mem
    intro b _
    exact N.smul_mem _ (linkSecondFormFrame_mem_normal A i p a b)

private theorem contDiffAt_chartPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec l → F} {q : Vec l} {m : ℕ} (hf : ContDiffAt ℝ (m + 1 : ℕ) f q) (a : Fin l) :
    ContDiffAt ℝ m (chartPartial a f) q := by
  have hd : ContDiffAt ℝ m (fderiv ℝ f) q := hf.fderiv_right (by simp)
  exact hd.clm_apply contDiffAt_const

/-- The chart values of (M I-J) on a smooth normal section are represented
by a smooth normal section on the whole link. -/
theorem LinkAtlas.exists_shiftedJacobi_smoothSection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (u : SmoothNormalSection A) :
    ∃ v : SmoothNormalSection A, ∀ (i : Fin A.count) (p : (A.param i).source),
      (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p := by
  choose F hF hframe using fun a : Fin d =>
    A.exists_continuous_linkFrameJet_all_orders hsphere u 2 (fun _ => a)
  choose B hB hform using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hsphere a b
  let U (θ : Γ) := (u.val θ).val
  let V (θ : Γ) := shift • U θ - ((∑ a, F a θ) +
    ∑ a, ∑ b, ⟪B a b θ, U θ⟫_ℝ • B a b θ)
  have hchart (i : Fin A.count) (p : (A.param i).source) :
      V ((A.param i) p.val) = shift • U ((A.param i) p.val) - linkJacobiAt A u i p := by
    simp only [V, U, linkJacobiAt, linkNormalLaplacianAt, hframe _ i p.val p.property,
      hform _ _ i p]
  have hmem (θ : Γ) : V θ ∈ sphericalNormalFiber Γ θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p : (A.param i).source :=
      ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
    have hpθ : (A.param i) p.val = θ := (A.param i).right_inv hi
    rw [← hpθ, hchart]
    let N := sphericalNormalFiber Γ ((A.param i) p.val)
    exact N.sub_mem (N.smul_mem shift (u.val ((A.param i) p.val)).property)
      (linkJacobiAt_mem_normal A u i p)
  let v : NormalSection Γ := fun θ => ⟨V θ, hmem θ⟩
  have hSmooth (i : Fin A.count) (m : ℕ) :
      ContDiffOn ℝ m (fun p : Vec l => (v (A.param i p)).val) (A.param i).source := by
    let f (q : Vec l) := U (A.param i q)
    let J (q : Vec l) :=
      (∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) q)⁻¹ (I 0) (I 1) •
        chartPartial (I 0) (chartPartial (I 1) f) q) +
      (∑ c, linkJacobiChartFirstCoefficient A i c q (chartPartial c f q)) +
      linkJacobiChartZeroCoefficient A i q (f q)
    have hJ : ContDiffOn ℝ m J (A.param i).source := by
      intro q hq
      have hn := (A.param i).open_source.mem_nhds hq
      have hf (k : ℕ) : ContDiffAt ℝ k f q := (u.property i k).contDiffAt hn
      have hf₁ (a : Fin l) : ContDiffAt ℝ m (chartPartial a f) q :=
        contDiffAt_chartPartial (hf (m + 1)) a
      have hf₂ (a b : Fin l) : ContDiffAt ℝ m (chartPartial a (chartPartial b f)) q :=
        contDiffAt_chartPartial (contDiffAt_chartPartial (hf (m + 1 + 1)) b) a
      apply ContDiffAt.contDiffWithinAt
      refine ((ContDiffAt.sum ?_).add (ContDiffAt.sum ?_)).add ?_
      · intro I _
        exact (A.contDiffAt_chartMetric_inv hq m (I 0) (I 1)).smul (hf₂ (I 0) (I 1))
      · intro c _
        have hc := (contDiffOn_infty.mp (A.contDiffOn_linkJacobiChartFirstCoefficient hsphere i c) m).contDiffAt hn
        exact hc.clm_apply (hf₁ c)
      · have hc := (contDiffOn_infty.mp (A.contDiffOn_linkJacobiChartZeroCoefficient hsphere i) m).contDiffAt hn
        exact hc.clm_apply (hf m)
    have hf : ContDiffOn ℝ m f (A.param i).source := u.property i m
    have hshift : ContDiffOn ℝ m (fun _ : Vec l => shift) (A.param i).source := contDiffOn_const
    apply ((hshift.smul hf).sub hJ).congr
    intro q hq
    change V (A.param i q) = shift • f q - J q
    rw [hchart i (⟨q, hq⟩ : (A.param i).source)]
    exact congrArg (fun z : Vec d => shift • f q - z)
      (A.linkJacobiAt_eq_chart_differential_operator hsphere u i ⟨q, hq⟩)
  exact ⟨⟨v, hSmooth⟩, hchart⟩

end

end Schauder
