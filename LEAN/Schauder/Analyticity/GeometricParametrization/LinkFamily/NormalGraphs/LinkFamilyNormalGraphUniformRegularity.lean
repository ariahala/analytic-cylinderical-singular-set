import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature

/-!
# Uniform regularity on small spherical normal graph charts

A convex neighborhood of each regular base chart point retains local
injectivity and an injective differential under uniformly small C¹ heights.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

section MeanValue

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem injective_of_norm_comp_sub_id_le_half (L : F →L[ℝ] E) (D : E →L[ℝ] F)
    (hD : ‖L.comp D - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    Function.Injective D := by
  intro u v huv
  have hz : (L.comp D) (u - v) = 0 := by
    simp only [ContinuousLinearMap.comp_apply, map_sub, huv, sub_self, map_zero]
  have he : (L.comp D - ContinuousLinearMap.id ℝ E) (u - v) = -(u - v) := by
    change (L.comp D) (u - v) - (u - v) = -(u - v)
    rw [hz, zero_sub]
  have h := (L.comp D - ContinuousLinearMap.id ℝ E).le_opNorm (u - v)
  rw [he, norm_neg] at h
  have hhalf := h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg (u - v)))
  have hzero : ‖u - v‖ ≤ 0 := by linarith only [hhalf]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

private theorem injOn_of_norm_comp_sub_id_le_half (L : F →L[ℝ] E) {s : Set E}
    (hs : Convex ℝ s) {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ∀ q ∈ s, HasFDerivAt f (D q) q)
    (hD : ∀ q ∈ s, ‖L.comp (D q) - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    Set.InjOn f s := by
  let g (q : E) := L (f q) - q
  have hg (q : E) (hq : q ∈ s) :
      HasFDerivWithinAt g (L.comp (D q) - ContinuousLinearMap.id ℝ E) s q := by
    have hL : HasFDerivAt L L (f q) := L.hasFDerivAt
    exact ((hL.comp q (hf q hq)).sub (hasFDerivAt_id q)).hasFDerivWithinAt
  intro x hx y hy hxy
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hD hx hy
  have he : g y - g x = x - y := by
    dsimp only [g]
    rw [hxy]
    abel
  rw [he, norm_sub_rev] at h
  have hzero : ‖y - x‖ ≤ 0 := by linarith only [h]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))).symm

end MeanValue

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1500000 in
/-- The compact closure of a sufficiently small chart ball lies in the
original chart source. A normal height that is C¹ and uniformly small in
value and differential on the ball gives an injective normalized graph
there, with an injective differential at every point of the ball. -/
theorem exists_normalGraphChart_regular_ball (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.closedBall p r ⊆ (A.param i).source ∧
      IsCompact (Metric.closedBall p r) ∧
      ∀ v : NormalSection Γ,
        ContDiffOn ℝ 1 (fun q => (v (A.param i q)).val) (Metric.ball p r) →
        (∀ q ∈ Metric.ball p r, ‖(v (A.param i q)).val‖ < ε ∧
          ‖fderiv ℝ (fun y => (v (A.param i y)).val) q‖ < ε) →
        let f := fun q => (linkNormalGraphChart A v i q).val
        Set.InjOn f (Metric.ball p r) ∧
          ∀ q ∈ Metric.ball p r, ContDiffAt ℝ 1 f q ∧ Function.Injective (fderiv ℝ f q) := by
  let x (q : Vec l) := (A.param i q).val
  let N (y : Vec d) := ‖y‖⁻¹ • y
  let I := ContinuousLinearMap.id ℝ (Vec l)
  have hx : ContDiffAt ℝ 2 x p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hN : ContDiffAt ℝ 2 N (x p) :=
    (analyticAt_sphericalNormalization (hsphere (A.param i p))).contDiffAt
  have hxD : HasFDerivAt x (fderiv ℝ x p) p := (hx.differentiableAt (by simp)).hasFDerivAt
  have hND : HasFDerivAt N (fderiv ℝ N (x p)) (x p) := (hN.differentiableAt (by simp)).hasFDerivAt
  have hNx : N ∘ x = x := by
    funext q
    change ‖x q‖⁻¹ • x q = x q
    rw [show ‖x q‖ = 1 from hsphere (A.param i q), inv_one, one_smul]
  have hNC := (hND.comp p hxD).fderiv
  rw [hNx] at hNC
  have hDx : Function.Injective (fderiv ℝ x p) := A.regular_param i p hp
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hDx
  have hLI : L.comp (fderiv ℝ x p) = I := ContinuousLinearMap.ext hL
  let z₀ : Vec l × Vec d × (Vec l →L[ℝ] Vec d) := (p, 0, 0)
  let w (z : Vec l × Vec d × (Vec l →L[ℝ] Vec d)) := x z.1 + z.2.1
  let B (z : Vec l × Vec d × (Vec l →L[ℝ] Vec d)) := fderiv ℝ x z.1 + z.2.2
  let K (z : Vec l × Vec d × (Vec l →L[ℝ] Vec d)) := (fderiv ℝ N (w z)).comp (B z)
  let P (z : Vec l × Vec d × (Vec l →L[ℝ] Vec d)) := L.comp (K z)
  have hw₀ : w z₀ = x p := by simp only [w, z₀, add_zero]
  have hP₀ : P z₀ = I := by
    change L.comp ((fderiv ℝ N (w z₀)).comp (fderiv ℝ x p + 0)) = I
    rw [hw₀, add_zero, ← hNC]
    exact hLI
  have hfirst : ContinuousAt (Prod.fst : Vec l × Vec d × (Vec l →L[ℝ] Vec d) → Vec l) z₀ :=
    continuousAt_fst
  have hheight : ContinuousAt (fun z : Vec l × Vec d × (Vec l →L[ℝ] Vec d) => z.2.1) z₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hheightD : ContinuousAt (fun z : Vec l × Vec d × (Vec l →L[ℝ] Vec d) => z.2.2) z₀ :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hxc : ContinuousAt (x ∘ Prod.fst) z₀ := hx.continuousAt.comp hfirst
  have hw : ContinuousAt w z₀ := hxc.add hheight
  have hxcD : ContinuousAt (fderiv ℝ x ∘ Prod.fst) z₀ :=
    ((hx.fderiv_right (m := 1) (by norm_num)).continuousAt).comp hfirst
  have hB : ContinuousAt B z₀ := hxcD.add hheightD
  have hNcD : ContinuousAt (fderiv ℝ N) (w z₀) := by
    rw [hw₀]
    exact (hN.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hNw : ContinuousAt (fderiv ℝ N ∘ w) z₀ := hNcD.comp hw
  have hK : ContinuousAt K z₀ := hNw.clm_comp hB
  have hLc : ContinuousAt (fun _ => L) z₀ := continuousAt_const
  have hP : ContinuousAt P z₀ := hLc.clm_comp hK
  have hnearP : ∀ᶠ z in 𝓝 z₀, ‖P z - I‖ < (1 / 2 : ℝ) := by
    have hc : ContinuousAt (fun z => ‖P z - I‖) z₀ := (hP.sub continuousAt_const).norm
    have hlt : ‖P z₀ - I‖ < (1 / 2 : ℝ) := by
      rw [hP₀, sub_self, norm_zero]
      norm_num
    exact hc.eventually_mem (Iio_mem_nhds hlt)
  have hnearN : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 N (w z) := by
    have hn : ∀ᶠ y in 𝓝 (w z₀), ContDiffAt ℝ 2 N y := by
      rw [hw₀]
      exact hN.eventually (by simp)
    exact hw.tendsto.eventually hn
  obtain ⟨ε, hε, hcontrols⟩ := Metric.eventually_nhds_iff_ball.mp (hnearN.and hnearP)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp (A.param i).open_source p hp
  let r := min (ρ / 2) ε
  have hr : 0 < r := lt_min (half_pos hρ) hε
  have hsub : Metric.closedBall p r ⊆ (A.param i).source :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))).trans hρsub
  refine ⟨r, ε, hr, hε, hsub, isCompact_closedBall _ _, ?_⟩
  intro v hv hsmall
  let V (q : Vec l) := (v (A.param i q)).val
  let F (q : Vec l) := (linkNormalGraphChart A v i q).val
  have hF (q : Vec l) (hq : q ∈ Metric.ball p r) :
      ContDiffAt ℝ 1 F q ∧ ‖L.comp (fderiv ℝ F q) - I‖ ≤ (1 / 2 : ℝ) := by
    let z := (q, V q, fderiv ℝ V q)
    have hz : z ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      change dist q p < ε ∧ dist (V q) 0 < ε ∧ dist (fderiv ℝ V q) 0 < ε
      rw [dist_zero_right, dist_zero_right]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _), hsmall q hq⟩
    have hqSource : q ∈ (A.param i).source := hsub (Metric.ball_subset_closedBall hq)
    have hxq : ContDiffAt ℝ 1 x q :=
      (A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hqSource)
    have hvq : ContDiffAt ℝ 1 V q := hv.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
    obtain ⟨hn, hnorm⟩ := hcontrols z hz
    have hNq : ContDiffAt ℝ 1 N (x q + V q) := hn.of_le (by norm_num)
    have hsum : ContDiffAt ℝ 1 (fun y => x y + V y) q := hxq.add hvq
    have hFq : ContDiffAt ℝ 1 (N ∘ fun y => x y + V y) q := hNq.comp q hsum
    have hNd : HasFDerivAt N (fderiv ℝ N (w z)) (w z) := (hn.differentiableAt (by simp)).hasFDerivAt
    have hxd : HasFDerivAt x (fderiv ℝ x q) q := (hxq.differentiableAt (by simp)).hasFDerivAt
    have hvd : HasFDerivAt V (fderiv ℝ V q) q := (hvq.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (N ∘ (x + V))
        ((fderiv ℝ N (w z)).comp (fderiv ℝ x q + fderiv ℝ V q)) q :=
      hNd.comp q (hxd.add hvd)
    have hFd : HasFDerivAt F (K z) q := hcomp
    refine ⟨hFq, ?_⟩
    rw [hFd.fderiv]
    exact hnorm.le
  change Set.InjOn F (Metric.ball p r) ∧ ∀ q ∈ Metric.ball p r,
    ContDiffAt ℝ 1 F q ∧ Function.Injective (fderiv ℝ F q)
  have hderiv (q : Vec l) (hq : q ∈ Metric.ball p r) : HasFDerivAt F (fderiv ℝ F q) q :=
    ((hF q hq).1.differentiableAt (by simp)).hasFDerivAt
  refine ⟨injOn_of_norm_comp_sub_id_le_half L (convex_ball p r) hderiv (fun q hq => (hF q hq).2), ?_⟩
  intro q hq
  exact ⟨(hF q hq).1, injective_of_norm_comp_sub_id_le_half L _ (hF q hq).2⟩

end Schauder.Analyticity
