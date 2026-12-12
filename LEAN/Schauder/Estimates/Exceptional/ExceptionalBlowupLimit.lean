import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Identifying a limit of the exceptional blow-up sequence and its jets. -/

namespace Schauder

open Filter Set
open scoped Topology

/-- Locally uniform convergence of the values and both derivative orders
identifies the limit jets even when the smooth domains vary with the sequence.
Each point only needs a neighborhood on which a tail is twice differentiable. -/
theorem contDiffOn_two_of_locallyUniform_jet_limits {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set V} (hΩ : IsOpen Ω) {u : ℕ → V → E} {v : V → E}
    {G : V → (V →L[ℝ] E)} {H : V → (V →L[ℝ] (V →L[ℝ] E))}
    (hreg : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y ∈ U, ContDiffAt ℝ 2 (u j) y)
    (hv : TendstoLocallyUniformlyOn u v atTop Ω)
    (hG : TendstoLocallyUniformlyOn (fun j => fderiv ℝ (u j)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun j => fderiv ℝ (fderiv ℝ (u j))) H atTop Ω) :
    ContDiffOn ℝ 2 v Ω ∧ EqOn (fderiv ℝ v) G Ω ∧ EqOn (fderiv ℝ (fderiv ℝ v)) H Ω := by
  have hlocal (x : V) (hx : x ∈ Ω) :
      ∀ᶠ p : ℕ × V in atTop ×ˢ 𝓝 x, ContDiffAt ℝ 2 (u p.1) p.2 := by
    obtain ⟨U, hU, hu⟩ := hreg x hx
    exact (hu.prod_mk (eventually_mem_set.mpr hU)).mono fun _ h => h.1 _ h.2
  have hderiv (x : V) (hx : x ∈ Ω) : HasFDerivAt v (G x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := (atTop : Filter ℕ)) (f := u)
    · simpa only [hΩ.nhdsWithin_eq hx] using (tendstoLocallyUniformlyOn_iff_filter.mp hG) x hx
    · exact (hlocal x hx).mono fun _ h => (h.differentiableAt (by decide)).hasFDerivAt
    · exact (eventually_mem_set.mpr (hΩ.mem_nhds hx)).mono fun _ hy => hv.tendsto_at hy
  have hsecond (x : V) (hx : x ∈ Ω) : HasFDerivAt G (H x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := (atTop : Filter ℕ))
      (f := fun j => fderiv ℝ (u j))
    · simpa only [hΩ.nhdsWithin_eq hx] using (tendstoLocallyUniformlyOn_iff_filter.mp hH) x hx
    · exact (hlocal x hx).mono fun _ h =>
        ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
    · exact (eventually_mem_set.mpr (hΩ.mem_nhds hx)).mono fun _ hy => hG.tendsto_at hy
  have hHc : ContinuousOn H Ω := by
    refine continuousOn_of_locally_uniform_approx_of_continuousWithinAt (f := H) (s := Ω) ?_
    intro x hx S hS
    obtain ⟨U, hU, hclose⟩ := hH S hS x hx
    obtain ⟨W, hW, htail⟩ := hreg x hx
    obtain ⟨j, hj, hj'⟩ := (hclose.and htail).exists
    have hjx := (hj' x (mem_of_mem_nhds hW)).fderiv_right (m := 1) (by decide)
    have hjc := (hjx.fderiv_right (m := 0) (by decide)).continuousAt.continuousWithinAt (s := Ω)
    exact ⟨U, hU, _, hjc, hj⟩
  have hG_eq : EqOn (fderiv ℝ v) G Ω := fun x hx => (hderiv x hx).fderiv
  have hH_eq : EqOn (fderiv ℝ G) H Ω := fun x hx => (hsecond x hx).fderiv
  have hGdiff : ContDiffOn ℝ 1 G Ω := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).mpr ⟨?_, by simp, ?_⟩
    · intro x hx
      exact (hsecond x hx).differentiableAt.differentiableWithinAt
    · exact contDiffOn_zero.mpr (hHc.congr hH_eq)
  refine ⟨?_, hG_eq, ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).mpr ⟨?_, by simp, hGdiff.congr hG_eq⟩
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have he : fderiv ℝ v =ᶠ[𝓝 x] G :=
      (eventually_mem_set.mpr (hΩ.mem_nhds hx)).mono fun _ hy => hG_eq hy
    exact he.fderiv_eq.trans (hH_eq hx)

end Schauder
