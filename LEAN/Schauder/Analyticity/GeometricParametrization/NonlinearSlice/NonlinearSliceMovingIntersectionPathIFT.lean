import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionIFT

/-! # Uniform invertibility and differentiation of a moving implicit graph -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

variable {E X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Around a model isomorphism, all the unknown derivatives of sufficiently small
pulled-back perturbations have uniformly bounded inverses. The closed product ball
and the threshold are independent of the perturbation. -/
theorem exists_uniform_inverse_of_pulledBack_perturbation
    (F₀ : E × X → Y) (L : X ≃L[ℝ] Y) (lift : E × X →L[ℝ] Z) (e₀ : E) (x₀ : X)
    {W : Set (E × X)} (hW : IsOpen W) (hcenter : (e₀, x₀) ∈ W)
    (hF : ContDiffOn ℝ ∞ F₀ W)
    (hmodel : (fderiv ℝ F₀ (e₀, x₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Y)) :
    ∃ ρ δ C : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < C ∧ closedBall e₀ ρ ×ˢ closedBall x₀ ρ ⊆ W ∧
      ∀ w ∈ closedBall e₀ ρ ×ˢ closedBall x₀ ρ, ∀ u : Z → Y,
        DifferentiableAt ℝ u (lift w) → ‖fderiv ℝ u (lift w)‖ ≤ δ →
        let D := fderiv ℝ (fun z => F₀ (w.1, z) + u (lift (w.1, z))) w.2
        D.IsInvertible ∧ ‖D.inverse‖ ≤ C := by
  let M := (L : X →L[ℝ] Y)
  let C := ‖M.inverse‖ + 1
  have hM : M.IsInvertible := ⟨L, rfl⟩
  have hC : ‖M.inverse‖ < C := lt_add_one _
  have hInv : ∀ᶠ D in 𝓝 M, D.IsInvertible ∧ ‖D.inverse‖ < C :=
    hM.eventually_nhds.and
      ((contDiffAt_map_inverse (n := 1) L).continuousAt.norm.tendsto.eventually_lt_const hC)
  obtain ⟨η, hη, hGood⟩ := Metric.eventually_nhds_iff_ball.mp hInv
  let D₀ (w : E × X) := (fderiv ℝ F₀ w).comp (inr ℝ E X)
  have hD : ContinuousAt D₀ (e₀, x₀) :=
    (((hF _ hcenter).contDiffAt (hW.mem_nhds hcenter)).continuousAt_fderiv (by simp)).clm_comp
      continuousAt_const
  have hNear : ∀ᶠ w in 𝓝 (e₀, x₀), D₀ w ∈ ball M (η / 2) :=
    hD.eventually_mem (by rw [show D₀ (e₀, x₀) = M from hmodel]; exact ball_mem_nhds _ (half_pos hη))
  have hWNear : ∀ᶠ w in 𝓝 (e₀, x₀), w ∈ W := hW.mem_nhds hcenter
  obtain ⟨r, hr, hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hWNear.and hNear)
  have hInside (w : E × X) (hw : w ∈ closedBall e₀ (r / 2) ×ˢ closedBall x₀ (r / 2)) :
      w ∈ W ∧ D₀ w ∈ ball M (η / 2) := by
    apply hBox
    exact (max_le (mem_closedBall.mp hw.1) (mem_closedBall.mp hw.2)).trans_lt (half_lt_self hr)
  let A := lift.comp (inr ℝ E X)
  let K := ‖A‖ + 1
  have hK : 0 < K := (norm_nonneg A).trans_lt (lt_add_one _)
  let δ := (η / 2) / K
  refine ⟨r / 2, δ, C, half_pos hr, div_pos (half_pos hη) hK,
    (norm_nonneg M.inverse).trans_lt hC, fun w hw => (hInside w hw).1, ?_⟩
  intro w hw u hu hsmall
  let D := fderiv ℝ (fun z => F₀ (w.1, z) + u (lift (w.1, z))) w.2
  have hIncl := hasFDerivAt_prodMk_right w.1 w.2 (𝕜 := ℝ)
  have hAt := (hF _ (hInside w hw).1).contDiffAt (hW.mem_nhds (hInside w hw).1)
  have hFD : D = D₀ w + (fderiv ℝ u (lift w)).comp A :=
    ((hAt.differentiableAt (by simp)).hasFDerivAt.comp w.2 hIncl).add
      (hu.hasFDerivAt.comp w.2 (lift.hasFDerivAt.comp w.2 hIncl)) |>.fderiv
  have hPert : ‖(fderiv ℝ u (lift w)).comp A‖ ≤ η / 2 := calc
    _ ≤ ‖fderiv ℝ u (lift w)‖ * ‖A‖ := opNorm_comp_le _ _
    _ ≤ δ * K := mul_le_mul hsmall (lt_add_one _).le (norm_nonneg _) (div_pos (half_pos hη) hK).le
    _ = η / 2 := div_mul_cancel₀ _ hK.ne'
  have hDM : D ∈ ball M η := by
    rw [mem_ball, dist_eq_norm, hFD, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have hOsc := mem_ball.mp (hInside w hw).2
    rw [dist_eq_norm] at hOsc
    linarith only [hOsc, hPert]
  exact ⟨(hGood _ hDM).1, (hGood _ hDM).2.le⟩

/-- On open product domains, a graph of unique regular zeros is jointly smooth.
No continuity of the selected roots is required. -/
theorem contDiffOn_implicitGraph_of_unique_roots [CompleteSpace E] [CompleteSpace Y]
    {F : E × X → Y} {g : E → X} {U : Set E} {V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    (hgraph : ∀ e ∈ U, g e ∈ V ∧ F (e, g e) = 0 ∧ ∀ x ∈ V, F (e, x) = 0 → x = g e)
    (hinv : ∀ e ∈ U, (fderiv ℝ (fun x => F (e, x)) (g e)).IsInvertible) :
    ContDiffOn ℝ ∞ g U := by
  intro e he
  obtain ⟨hge, hzero, huniq⟩ := hgraph e he
  have hAt := (hF (e, g e) ⟨he, hge⟩).contDiffAt ((hU.prod hV).mem_nhds ⟨he, hge⟩)
  have hRestrict := (hAt.differentiableAt (by simp)).hasFDerivAt.comp (g e)
    (hasFDerivAt_prodMk_right e (g e))
  have hD : ((fderiv ℝ F (e, g e)).comp (inr ℝ E X)).IsInvertible := by
    rw [← hRestrict.fderiv]
    exact hinv e he
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let J := hAt.implicitFunction hn hD
  have hJ : ContDiffAt ℝ ∞ J e := hAt.contDiffAt_implicitFunction hn hD
  have hJe : J e = g e := hAt.implicitFunction_apply_self hn hD
  have hJB : ∀ᶠ p in 𝓝 e, J p ∈ V :=
    hJ.continuousAt.eventually_mem (hV.mem_nhds (hJe.symm ▸ hge))
  have hJF := hAt.eventually_apply_implicitFunction hn hD
  have hEq : g =ᶠ[𝓝 e] J := by
    filter_upwards [hU.mem_nhds he, hJB, hJF] with p hp hpV hpF
    exact ((hgraph p hp).2.2 (J p) hpV (hpF.trans hzero)).symm
  exact (hJ.congr_of_eventuallyEq hEq).contDiffWithinAt

omit [CompleteSpace X] in
/-- Differentiating a regular zero along a scalar parameter gives the negative
inverse unknown derivative applied to the parameter derivative. -/
theorem hasDerivAt_implicitGraph_of_eq_zero
    {F : ℝ × X → Y} {g : ℝ → X} {t : ℝ} {v : Y}
    (hF : DifferentiableAt ℝ F (t, g t)) (hg : DifferentiableAt ℝ g t)
    (hzero : ∀ᶠ s in 𝓝 t, F (s, g s) = 0)
    (ht : HasDerivAt (fun s => F (s, g t)) v t)
    (hD : (fderiv ℝ (fun z => F (t, z)) (g t)).IsInvertible) :
    HasDerivAt g (-((fderiv ℝ (fun z => F (t, z)) (g t)).inverse v)) t := by
  let A := fderiv ℝ F (t, g t)
  let D := fderiv ℝ (fun z => F (t, z)) (g t)
  let g' := deriv g t
  have hpath : HasDerivAt (fun s => F (s, g s)) (A (1, g')) t :=
    hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hg.hasDerivAt)
  have hz : A (1, g') = 0 :=
    hpath.unique ((hasDerivAt_const t (0 : Y)).congr_of_eventuallyEq hzero)
  have hslice : HasDerivAt (fun s => (s, g t)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (g t))
  have hleft : A (1, 0) = v := (hF.hasFDerivAt.comp_hasDerivAt t hslice).unique ht
  have hright : D = A.comp (inr ℝ ℝ X) :=
    (hF.hasFDerivAt.comp (g t) (hasFDerivAt_prodMk_right t (g t))).fderiv
  have hd : D g' = -v := by
    apply eq_neg_of_add_eq_zero_left
    calc
      D g' + v = A (0, g') + A (1, 0) := by rw [hright, ← hleft]; rfl
      _ = A (1, g') := by rw [← map_add]; simp
      _ = 0 := hz
  have hg' : g' = -(D.inverse v) := by
    rw [← hD.inverse_apply_self g', hd, map_neg]
  exact hg'.symm ▸ hg.hasDerivAt

end Schauder.Analyticity
