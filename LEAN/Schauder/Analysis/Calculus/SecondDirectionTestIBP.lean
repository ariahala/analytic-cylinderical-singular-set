import Schauder.Basic
import Schauder.PDE.Heat.Kernel.GaussianMoment

namespace Schauder

open Filter MeasureTheory
open scoped Topology

private theorem testIBP_fderiv_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {g : E → F} {m n} (hs : IsOpen s)
    (hg : ContDiffOn ℝ n g s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fderiv ℝ g) s := by
  first
  | exact hg.fderiv_of_isOpen hs hmn
  | exact hg.fderiv_of_isOpen hmn hs
  | refine (hg.fderivWithin hs.uniqueDiffOn hmn).congr ?_
    intro x hx
    first
    | rw [fderivWithin_of_mem_nhds (hs.mem_nhds hx)]
    | rw [fderivWithin_of_isOpen hs hx]
    | rw [fderivWithin_eq_fderiv (hs.mem_nhds hx)]

private theorem testIBP_fderiv_zero_of_eventuallyEq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (h : g =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ g x = 0 := by
  have hzero : HasFDerivAt (fun _ : E => (0 : F)) (0 : E →L[ℝ] F) x := by
    fun_prop
  exact (h.fderiv_eq (𝕜 := ℝ)).trans hzero.fderiv

private theorem testIBP_hasFDerivAt_direction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (e : E) (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    HasFDerivAt (fun y => fderiv ℝ g y e)
      ((ContinuousLinearMap.apply ℝ F e).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
  (ContinuousLinearMap.apply ℝ F e).hasFDerivAt.comp x hg.hasFDerivAt

/-- Two integrations by parts in a fixed direction, with the test function
supported inside the open set where the vector-valued function is `C²`. -/
theorem integral_second_direction_test_eq
    {N d : ℕ} {Ω : Set (Vec N)} (hΩ : IsOpen Ω) (e : Vec N)
    {u : Vec N → Vec d} {φ : Vec N → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x, φ x • fderiv ℝ (fderiv ℝ u) x e e) =
      ∫ x, fderiv ℝ (fderiv ℝ φ) x e e • u x := by
  let J : Vec N → Vec d := fun x => φ x • fderiv ℝ u x e - fderiv ℝ φ x e • u x
  let A : Vec N → Vec d := fun x => φ x • fderiv ℝ (fderiv ℝ u) x e e
  let B : Vec N → Vec d := fun x => fderiv ℝ (fderiv ℝ φ) x e e • u x
  have hclosed : IsClosed (tsupport φ) := isClosed_closure
  have hoff {x : Vec N} (hx : x ∉ tsupport φ) :
      ∀ᶠ y in 𝓝 x, y ∉ tsupport φ :=
    hclosed.isOpen_compl.mem_nhds hx
  have hφzero {x : Vec N} (hx : x ∉ tsupport φ) : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hoff hx] with y hy
    by_contra h
    exact hy (subset_closure (show y ∈ Function.support φ from h))
  have hDφzero {x : Vec N} (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 :=
    testIBP_fderiv_zero_of_eventuallyEq (hφzero hx)
  have hDDφzero {x : Vec N} (hx : x ∉ tsupport φ) :
      fderiv ℝ (fderiv ℝ φ) x = 0 := by
    have heq : fderiv ℝ φ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hoff hx] with y hy using hDφzero hy
    exact testIBP_fderiv_zero_of_eventuallyEq heq
  have hJzero {x : Vec N} (hx : x ∉ tsupport φ) : J x = 0 := by
    simp [J, (hφzero hx).eq_of_nhds, hDφzero hx]
  have hAzero {x : Vec N} (hx : x ∉ tsupport φ) : A x = 0 := by
    simp [A, (hφzero hx).eq_of_nhds]
  have hBzero {x : Vec N} (hx : x ∉ tsupport φ) : B x = 0 := by
    simp [B, hDDφzero hx]
  have hcompact {F : Type} [Zero F] {g : Vec N → F}
      (hg : ∀ x ∉ tsupport φ, g x = 0) : HasCompactSupport g := by
    change IsCompact (tsupport g)
    exact hφc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => by
        by_contra hn
        exact hx (hg x hn)) hclosed)
  have hlocContinuous {g : Vec N → Vec d}
      (hg : ContinuousOn g Ω) (hzero : ∀ x ∉ tsupport φ, g x = 0) : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (hg x (hφΩ hx)).continuousAt (hΩ.mem_nhds (hφΩ hx))
    · have heq : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hoff hx] with y hy using hzero y hy
      have hc : ContinuousAt (fun _ : Vec N => (0 : Vec d)) x := continuousAt_const
      first
      | exact hc.congr heq
      | exact hc.congr heq.symm
  have hφOn : ContDiffOn ℝ 2 φ Ω := hφ.contDiffOn
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω :=
    testIBP_fderiv_on hΩ hu (by first | rfl | norm_num)
  have hdφ : ContDiffOn ℝ 1 (fderiv ℝ φ) Ω :=
    testIBP_fderiv_on hΩ hφOn (by first | rfl | norm_num)
  have hddu : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ u)) Ω :=
    testIBP_fderiv_on hΩ hdu (by first | rfl | norm_num)
  have hddφ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ φ)) Ω :=
    testIBP_fderiv_on hΩ hdφ (by first | rfl | norm_num)
  have hJOn : ContDiffOn ℝ 1 J Ω := by
    exact ((hφOn.of_le (by norm_num)).smul (hdu.clm_apply contDiffOn_const)).sub
      ((hdφ.clm_apply contDiffOn_const).smul (hu.of_le (by norm_num)))
  have hJ : ContDiff ℝ 1 J := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hJOn.contDiffAt (hΩ.mem_nhds (hφΩ hx))
    · have heq : J =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hoff hx] with y hy using hJzero hy
      have hc : ContDiffAt ℝ 1 (fun _ : Vec N => (0 : Vec d)) x := contDiffAt_const
      first
      | exact hc.congr_of_eventuallyEq heq
      | exact hc.congr_of_eventuallyEq heq.symm
  have he : ContDiffOn ℝ 0 (fun _ : Vec N => e) Ω := contDiffOn_const
  have hDDeu : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ u) x e e) Ω :=
    ((hddu.clm_apply he).clm_apply he).continuousOn
  have hDDeφ : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ φ) x e e) Ω :=
    ((hddφ.clm_apply he).clm_apply he).continuousOn
  have hAc : Continuous A :=
    hlocContinuous (g := A) (hφOn.continuousOn.smul hDDeu) (fun x hx => hAzero hx)
  have hBc : Continuous B :=
    hlocContinuous (g := B) (hDDeφ.smul hu.continuousOn) (fun x hx => hBzero hx)
  have hAi : Integrable A :=
    hAc.integrable_of_hasCompactSupport (hcompact (g := A) fun _ hx => hAzero hx)
  have hBi : Integrable B :=
    hBc.integrable_of_hasCompactSupport (hcompact (g := B) fun _ hx => hBzero hx)
  have hJdiff : Differentiable ℝ J := hJ.differentiable (by norm_num)
  have hDJ (x : Vec N) : fderiv ℝ J x e = A x - B x := by
    by_cases hx : x ∈ tsupport φ
    · have hxΩ := hφΩ hx
      have hn := hΩ.mem_nhds hxΩ
      have hux : DifferentiableAt ℝ u x :=
        ((hu.differentiableOn (by norm_num)) x hxΩ).differentiableAt hn
      have hφx : DifferentiableAt ℝ φ x := hφ.differentiable (by norm_num) x
      have hdux : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((hdu.differentiableOn (by norm_num)) x hxΩ).differentiableAt hn
      have hdφx : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hdφ.differentiableOn (by norm_num)) x hxΩ).differentiableAt hn
      have hJx := (hφx.hasFDerivAt.smul (testIBP_hasFDerivAt_direction e hdux)).sub
        ((testIBP_hasFDerivAt_direction e hdφx).smul hux.hasFDerivAt)
      change fderiv ℝ ((φ • fun y => fderiv ℝ u y e) - (fun y => fderiv ℝ φ y e) • u) x e =
        A x - B x
      rw [hJx.fderiv]
      simp [A, B] <;> abel
    · have heq : J =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hoff hx] with y hy using hJzero hy
      rw [testIBP_fderiv_zero_of_eventuallyEq heq, hAzero hx, hBzero hx]
      simp
  change (∫ x, A x) = ∫ x, B x
  ext i
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, A x) = L (∫ x, B x)
  have hLi : Integrable (fun x => L (J x)) :=
    (L.continuous.comp hJ.continuous).integrable_of_hasCompactSupport
      (hcompact (g := fun x => L (J x)) fun x hx => by rw [hJzero hx, map_zero])
  have hLA : Integrable (fun x => L (A x)) := L.integrable_comp hAi
  have hLB : Integrable (fun x => L (B x)) := L.integrable_comp hBi
  have hDL : (fun x => fderiv ℝ (fun y => L (J y)) x e) =
      fun x => L (A x) - L (B x) := by
    funext x
    change fderiv ℝ (L ∘ J) x e = L (A x) - L (B x)
    rw [(L.hasFDerivAt.comp x (hJdiff x).hasFDerivAt).fderiv]
    change L (fderiv ℝ J x e) = L (A x) - L (B x)
    rw [hDJ, map_sub]
  have hLdiff : Differentiable ℝ (fun x => L (J x)) :=
    L.differentiable.comp hJdiff
  have hDLi : Integrable (fun x => fderiv ℝ (fun y => L (J y)) x e) := by
    rw [hDL]
    exact hLA.sub hLB
  have hz := integral_directional_derivative_eq_zero
    (volume : Measure (Vec N)) e hLdiff hLi hDLi
  rw [hDL, integral_sub hLA hLB] at hz
  calc
    L (∫ x, A x) = ∫ x, L (A x) := by
      first
      | exact (L.integral_comp_comm hAi).symm
      | exact L.integral_comp_comm hAi
    _ = ∫ x, L (B x) := sub_eq_zero.mp hz
    _ = L (∫ x, B x) := by
      first
      | exact L.integral_comp_comm hBi
      | exact (L.integral_comp_comm hBi).symm

end Schauder
