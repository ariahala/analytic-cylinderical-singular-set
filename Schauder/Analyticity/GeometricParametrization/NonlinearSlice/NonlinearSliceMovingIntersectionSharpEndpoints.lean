import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionJetComposition
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionEndpoints
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-! # Sharp endpoint estimates from the spatial Hölder norm of the velocity

The time derivative commutes with spatial derivatives through order `m` for a jointly
`C^{m+1}` path. The mean value estimate applied to a difference of two spatial jets then
retains the top Hölder exponent at the endpoints of the interpolation.
-/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem iteratedFDeriv_directional_at (f : E → Y) (w : E) (i : ℕ) {p : E}
    (hf : ContDiffAt ℝ (i + 1 : ℕ) f p) :
    iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ f x w) p = fderiv ℝ (iteratedFDeriv ℝ i f) p w := by
  induction i generalizing p with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ i f) p := hf.iteratedFDeriv_right (by
      exact_mod_cast (show 2 + i ≤ i + 1 + 1 by omega))
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) p :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have he : iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ f x w) =ᶠ[𝓝 p]
        fun x ↦ fderiv ℝ (iteratedFDeriv ℝ i f) x w := by
      filter_upwards [hf.eventually (by simp)] with x hx
      exact ih (hx.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      he.fderiv_eq, LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) Y).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ i f)) (x := p), ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext v : 1
    rw [TauCeti.fderiv_clm_apply_const_apply hD]
    exact hg.isSymmSndFDerivAt (by simp) v w

private theorem eventually_timeDerivative_slice {f : ℝ × E → Y} {t : ℝ} {p : E} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f (t, p)) :
    (fun e ↦ deriv (fun σ ↦ f (σ, e)) t) =ᶠ[𝓝 p] fun e ↦ fderiv ℝ f (t, e) (1, 0) := by
  have hx : ContinuousAt (fun e : E ↦ (t, e)) p := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hx.tendsto.eventually (hf.eventually (by simp))] with e he
  have hte : HasDerivAt (fun σ ↦ (σ, e)) ((1, 0) : ℝ × E) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t e)
  exact ((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hte).deriv

/-- Taking the time derivative of a joint path costs one order of spatial regularity. -/
theorem contDiffAt_spatial_timeDerivative {f : ℝ × E → Y} {t : ℝ} {p : E} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f (t, p)) :
    ContDiffAt ℝ m (fun e ↦ deriv (fun σ ↦ f (σ, e)) t) p := by
  have hV : ContDiffAt ℝ m (fun z ↦ fderiv ℝ f z ((1, 0) : ℝ × E)) (t, p) :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact (hV.comp p (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    (eventually_timeDerivative_slice hf)

/-- Differentiating the spatial jet in time gives precisely the corresponding spatial jet
of the time derivative. The regularity assumption is local at the joint observation point. -/
theorem hasDerivAt_spatialJet_of_joint (f : ℝ × E → Y) (t : ℝ) (x : E) (j : ℕ)
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f (t, x)) :
    HasDerivAt (fun σ ↦ iteratedFDeriv ℝ j (fun e ↦ f (σ, e)) x)
      (iteratedFDeriv ℝ j (fun e ↦ deriv (fun σ ↦ f (σ, e)) t) x) t := by
  let u : ℝ × E := (1, 0)
  let V := fun z ↦ fderiv ℝ f z u
  let H := iteratedFDeriv ℝ j f
  let P := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y)
    (fun _ : Fin j ↦ ContinuousLinearMap.inr ℝ ℝ E)
  have hV : ContDiffAt ℝ j V (t, x) := (hf.fderiv_right (m := j) (by simp)).clm_apply contDiffAt_const
  have hH : DifferentiableAt ℝ H (t, x) := hf.differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have hdt : HasDerivAt (fun σ ↦ (σ, x)) u t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hP : HasDerivAt (fun σ ↦ P (H (σ, x))) (P (fderiv ℝ H (t, x) u)) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hH.hasFDerivAt.comp_hasDerivAt t hdt)
  have hspatial : (fun σ ↦ iteratedFDeriv ℝ j (fun e ↦ f (σ, e)) x) =ᶠ[𝓝 t]
      fun σ ↦ P (H (σ, x)) := by
    have ht : ContinuousAt (fun σ : ℝ ↦ (σ, x)) t := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.tendsto.eventually (hf.eventually (by simp))] with σ hσ
    exact iteratedFDeriv_fixed_first f σ x j (hσ.of_le (Nat.cast_le.mpr (Nat.le_succ j)))
  have hvel : (fun e ↦ deriv (fun σ ↦ f (σ, e)) t) =ᶠ[𝓝 x] fun e ↦ V (t, e) :=
    eventually_timeDerivative_slice hf
  rw [(hvel.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fixed_first V t x j hV]
  change HasDerivAt _ (P (iteratedFDeriv ℝ j V (t, x))) t
  rw [show iteratedFDeriv ℝ j V (t, x) = fderiv ℝ H (t, x) u from
    iteratedFDeriv_directional_at f u j hf]
  exact hP.congr_of_eventuallyEq hspatial

/-- A uniform `C^{m,γ}` velocity bound on the unit time interval gives the same bound
for the endpoint difference, including the two-point seminorm. No derivative above order
`m+1` of the joint path is required. -/
theorem horizontalHolderBound_sub_endpoints_of_velocity
    {S : Set E} {f : ℝ × E → Y} {m : ℕ} {γ B : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, ContDiffAt ℝ (m + 1 : ℕ) f (t, p))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HorizontalHolderBound S
      (fun p ↦ deriv (fun σ ↦ f (σ, p)) t) m γ B) :
    HorizontalHolderBound S (fun p ↦ f (1, p) - f (0, p)) m γ B := by
  let J := fun (j : ℕ) (t : ℝ) (p : E) ↦ iteratedFDeriv ℝ j (fun e ↦ f (t, e)) p
  let V := fun (j : ℕ) (t : ℝ) (p : E) ↦ iteratedFDeriv ℝ j
    (fun e ↦ deriv (fun σ ↦ f (σ, e)) t) p
  have hd (j : ℕ) (hj : j ≤ m) (p : E) (hp : p ∈ S) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun σ ↦ J j σ p) (V j t p) t :=
    hasDerivAt_spatialJet_of_joint f t p j ((hf t ht p hp).of_le (Nat.cast_le.mpr (Nat.succ_le_succ hj)))
  have hjdiff (j : ℕ) (hj : j ≤ m) (p : E) (hp : p ∈ S) :
      iteratedFDeriv ℝ j (fun e ↦ f (1, e) - f (0, e)) p = J j 1 p - J j 0 p := by
    have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ j (fun e ↦ f (t, e)) p :=
      ((hf t ht p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (Nat.cast_le.mpr (by omega))
    exact iteratedFDeriv_sub_apply (hslice 1 ⟨zero_le_one, le_rfl⟩) (hslice 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [hjdiff j hj p hp]
    exact norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ (hd j hj p hp t ht).hasDerivWithinAt)
      (fun t ht ↦ (hv t (Ico_subset_Icc_self ht)).1 j hj p hp)
  · rw [hjdiff m le_rfl p hp, hjdiff m le_rfl q hq]
    rw [show J m 1 p - J m 0 p - (J m 1 q - J m 0 q) =
      (J m 1 p - J m 1 q) - (J m 0 p - J m 0 q) by abel]
    exact norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht ↦ ((hd m le_rfl p hp t ht).sub (hd m le_rfl q hq t ht)).hasDerivWithinAt)
      (fun t ht ↦ (hv t (Ico_subset_Icc_self ht)).2 p hp q hq)

end Schauder.Analyticity
