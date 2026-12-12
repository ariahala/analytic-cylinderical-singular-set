import Schauder.Geometry.Link.Spectral.LinkTranslationKernel
import Schauder.Geometry.Link.Charts.LinkCone
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.ODE.ExistUnique

/-! # Local straight lines from a translation in the kernel

A left inverse of the parametrization differential at the observation point yields an
autonomous vector field in radial chart coordinates. Its integral curve has constant
ambient velocity and stays in the positive radial chart for a two-sided interval.
-/

namespace Schauder

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology

private theorem eventually_line_mem_image_of_tangent
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} {c : F} {U : Set E}
    (hU : U ∈ 𝓝 p) (hf : ContDiffAt ℝ 2 f p) (hleft : (fderiv ℝ f p).HasLeftInverse)
    (htan : ∀ᶠ x in 𝓝 p, ∃ v, fderiv ℝ f x v = c) :
    ∀ᶠ t : ℝ in 𝓝 0, f p + t • c ∈ f '' U := by
  obtain ⟨L, hL⟩ := hleft
  let A := fun x ↦ L.comp (fderiv ℝ f x)
  have hA : ContDiffAt ℝ 1 A p := contDiffAt_const.clm_comp (hf.fderiv_right (by norm_num))
  have hAp : A p = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hL
  have hinv : (A p).IsInvertible := hAp ▸ ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  let V := fun x ↦ (A x).inverse (L c)
  have hV : ContDiffAt ℝ 1 V p := ((hinv.contDiffAt_map_inverse (𝕜 := ℝ)).comp p hA).clm_apply
    contDiffAt_const
  have hpush : ∀ᶠ x in 𝓝 p, fderiv ℝ f x (V x) = c := by
    filter_upwards [hA.continuousAt.tendsto.eventually hinv.eventually_nhds, htan] with x hx hv
    obtain ⟨v, hv⟩ := hv
    have he : L c = A x v := congrArg L hv.symm
    simpa only [V, he, hx.inverse_apply_self] using hv
  obtain ⟨α, hα₀, ε, hε, hα⟩ := hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hI : Ioo (0 - ε) (0 + ε) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hαt : Tendsto α (𝓝 0) (𝓝 p) := hα₀ ▸
    (hα 0 ⟨by linarith, by linarith⟩).continuousAt.tendsto
  have hcurve : ∀ᶠ t : ℝ in 𝓝 0, α t ∈ U ∧ HasDerivAt (fun s ↦ f (α s)) c t := by
    filter_upwards [hI, hαt.eventually hpush, hαt.eventually (hf.eventually (by simp)),
      hαt.eventually hU] with t ht hpush' hft hin
    exact ⟨hin, hpush' ▸ ((hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hα t ht))⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcurve
  let g := fun s : ℝ ↦ f p + s • c
  have hg (s : ℝ) : HasDerivAt g c s := by
    simpa only [g, one_smul, zero_add, Pi.add_def] using
      (hasDerivAt_const s (f p)).add ((hasDerivAt_id' s).smul_const c)
  have heq : EqOn (fun s ↦ f (α s)) g (ball 0 r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℝ) r).isPreconnected
      (fun s hs ↦ (hball hs).2.differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hball hs).2.deriv.trans (hg s).deriv.symm)
      (mem_ball_self hr) (by simp [g, hα₀])
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with s hs using ⟨α s, (hball hs).1, heq hs⟩

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- At every nonzero cone point a translation in the order-zero jet kernel generates a
two-sided segment of the corresponding ambient straight line inside the radial cone. -/
theorem eventually_mem_radialCone_add_smul_of_linkTranslationJetLinear_eq_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d)
    (hc : linkTranslationJetLinear A hsphere c = 0) {x : Vec d} (hx : x ∈ radialCone Γ)
    (hx₀ : x ≠ 0) : ∀ᶠ t : ℝ in 𝓝 0, x + t • c ∈ radialCone Γ := by
  obtain ⟨r, θ, hr, rfl⟩ := (mem_insert_iff.mp hx).resolve_left hx₀
  obtain ⟨i, hi⟩ := A.covers θ
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target hi
  let g := fun q : Vec l ↦ (A.param i q).val
  let f := fun q : ℝ × Vec l ↦ q.1 • g q.2
  let U := Ioi (0 : ℝ) ×ˢ (A.param i).source
  have ho : IsOpen U := isOpen_Ioi.prod (A.param i).open_source
  have hbase : ((1 : ℝ), p) ∈ U := ⟨show (0 : ℝ) < 1 by norm_num, hp⟩
  have hg (q : Vec l) (hq : q ∈ (A.param i).source) : ContDiffAt ℝ 2 g q :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hq)
  have hf : ContDiffAt ℝ 2 f (1, p) :=
    contDiffAt_fst.smul ((hg p hp).comp (f := Prod.snd) ((1 : ℝ), p) contDiffAt_snd)
  have hleft : (fderiv ℝ f (1, p)).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (A.injective_fderiv_coneChart hsphere hp)
  have htan : ∀ᶠ q in 𝓝 ((1 : ℝ), p), ∃ v, fderiv ℝ f q v = c := by
    filter_upwards [ho.mem_nhds hbase] with q hq
    obtain ⟨a, v, hv⟩ := exists_radial_chart_velocity_of_linkTranslationJetLinear_eq_zero A hsphere c hc hq.2 hq.1
    refine ⟨(a, v), ?_⟩
    have hdg := (hg q.2 hq.2).differentiableAt (by norm_num)
    have hdf : HasFDerivAt f
        (q.1 • (fderiv ℝ g q.2).comp (snd ℝ ℝ (Vec l)) + (fst ℝ ℝ (Vec l)).smulRight (g q.2)) q :=
      (hasFDerivAt_fst (p := q)).smul (hdg.hasFDerivAt.comp q hasFDerivAt_snd)
    rw [hdf.fderiv]
    change q.1 • fderiv ℝ g q.2 v + a • g q.2 = c
    rw [add_comm]
    exact hv.symm
  have hline := eventually_line_mem_image_of_tangent (ho.mem_nhds hbase) hf hleft htan
  have hscale : Tendsto (fun t : ℝ ↦ t / r) (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt (fun t : ℝ ↦ t / r) 0 := continuousAt_id.div_const r
    simpa only [zero_div] using ht.tendsto
  filter_upwards [hscale.eventually hline] with t ht
  obtain ⟨q, hq, hqeq⟩ := ht
  have he : f (1, p) = θ.val := by simp only [f, g, p, (A.param i).right_inv hi, one_smul]
  apply mem_insert_of_mem
  refine ⟨r * q.1, A.param i q.2, mul_pos hr hq.1, ?_⟩
  calc
    _ = r • (f (1, p) + (t / r) • c) := by
      rw [he, smul_add, smul_smul, show r * (t / r) = t by field_simp [hr.ne']]
    _ = r • f q := congrArg (r • ·) hqeq.symm
    _ = _ := (mul_smul ..).symm

end Schauder
