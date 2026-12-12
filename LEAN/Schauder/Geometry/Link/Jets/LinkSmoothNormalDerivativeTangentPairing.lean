import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Manifold Topology

/-- Differentiating a smooth normal section against a chart tangent vector
recovers the tangential pairing of its ordinary chart derivative. -/
theorem LinkAtlas.inner_chartPartial_smoothNormalSection_chartVector
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) (i : Fin A.count) (p : Vec l)
    (hp : p ∈ (A.param i).source) (a b : Fin l) :
    let x : Vec l → Γ := A.param i
    let U : Vec l → Vec d := fun q => (u.val (x q) : Vec d)
    ⟪chartPartial a U p, linkChartVector x b p⟫_ℝ =
      -⟪U p, chartPartial a (linkChartVector x b) p⟫_ℝ := by
  intro x U
  let V := linkChartVector x b
  let e := EuclideanSpace.single a (1 : ℝ)
  have horth (q : Vec l) (hq : q ∈ (A.param i).source) : ⟪U q, V q⟫_ℝ = 0 := by
    have hV : V q ∈ linkTangentFiber Γ (x q) := by
      change V q ∈ linkTangentFiber Γ ((A.param i) q)
      rw [A.linkTangentFiber_eq_range_chartDerivative hq]
      exact ⟨EuclideanSpace.single b 1, rfl⟩
    have hU : U q ∈ sphericalNormalFiber Γ (x q) := (u.val (x q)).property
    rw [sphericalNormalFiber, Submodule.span_insert, ← linkTangentFiber] at hU
    change ∀ w ∈ (ℝ ∙ (x q).val) ⊔ linkTangentFiber Γ (x q),
      ⟪w, U q⟫_ℝ = 0 at hU
    rw [real_inner_comm]
    exact hU (V q) (Submodule.mem_sup_right hV)
  have hU : DifferentiableAt ℝ U p := by
    letI := A.chartedSpace
    letI := A.isManifold
    have hUm : MDifferentiableAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) U p :=
      (((SmoothNormalSection.contMDiff_ambient A u) (x p)).mdifferentiableAt
        (by simp)).comp p ((A.contMDiffAt_param hp).mdifferentiableAt (by simp))
    first
    | exact hUm.differentiableAt
    | exact mdifferentiableAt_iff_differentiableAt.mp hUm
  have hx : ContDiffAt ℝ 2 (fun q : Vec l => (x q).val) p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hDx : ContDiffAt ℝ 1 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    hx.fderiv_right (by norm_num)
  have hV : DifferentiableAt ℝ V p := by
    let ev : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
      ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single b 1)
    have hVc : ContDiffAt ℝ 1 V p := by
      change ContDiffAt ℝ 1 (ev ∘ fderiv ℝ (fun q : Vec l => (x q).val)) p
      exact ev.contDiff.contDiffAt.comp p hDx
    exact hVc.differentiableAt (by norm_num)
  let line (t : ℝ) := p + t • e
  have hline₀ : line 0 = p := by simp [line]
  have hline : HasDerivAt line e 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hUline : HasDerivAt (fun t => U (line t)) (chartPartial a U p) 0 := by
    have hD : HasFDerivAt U (fderiv ℝ U p) (line 0) := by
      rw [hline₀]
      exact hU.hasFDerivAt
    exact hD.comp_hasDerivAt 0 hline
  have hVline : HasDerivAt (fun t => V (line t)) (chartPartial a V p) 0 := by
    have hD : HasFDerivAt V (fderiv ℝ V p) (line 0) := by
      rw [hline₀]
      exact hV.hasFDerivAt
    exact hD.comp_hasDerivAt 0 hline
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ (A.param i).source := by
    apply hline.continuousAt
    rw [hline₀]
    exact (A.param i).open_source.mem_nhds hp
  have hzero : HasDerivAt (fun t => ⟪U (line t), V (line t)⟫_ℝ) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    exact horth (line t) ht
  have hsum : ⟪chartPartial a U p, V p⟫_ℝ + ⟪U p, chartPartial a V p⟫_ℝ = 0 := by
    simpa only [hline₀, add_comm] using (HasDerivAt.inner ℝ hUline hVline).unique hzero
  exact eq_neg_of_add_eq_zero_left hsum

end Schauder
