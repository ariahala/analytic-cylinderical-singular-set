import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Differentiation of compact angular fields in the uniform norm -/

namespace Schauder.Analyticity

open Filter Set ContinuousLinearMap
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

private def pointwiseContinuousMultilinear {j : ℕ}
    (D : C(K, E [×j]→L[ℝ] F)) : E [×j]→L[ℝ] C(K, F) := by
  let M : (Π _ : Fin j, E) →ₘₗ[ℝ] C(K, F) :=
    { toFun := fun v => ⟨fun θ => D θ v, (continuous_eval_const v).comp D.continuous⟩
      map_update_add' := fun v i x y => by
        ext θ
        exact (D θ).map_update_add v i x y
      map_update_smul' := fun v i a x => by
        ext θ
        exact (D θ).map_update_smul v i a x }
  exact M.mkContinuous ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).2 fun θ =>
    ((D θ).le_opNorm v).trans (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm θ)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))))

private theorem pointwiseContinuousMultilinear_apply {j : ℕ}
    (D : C(K, E [×j]→L[ℝ] F)) (v : Fin j → E) (θ : K) :
    pointwiseContinuousMultilinear D v θ = D θ v :=
  rfl

private theorem norm_pointwiseContinuousMultilinear_le {j : ℕ}
    (D : C(K, E [×j]→L[ℝ] F)) : ‖pointwiseContinuousMultilinear D‖ ≤ ‖D‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg D)
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro θ
  rw [pointwiseContinuousMultilinear_apply]
  exact ((D θ).le_opNorm v).trans (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm θ)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

private def pointwiseContinuousMultilinearL (j : ℕ) :
    C(K, E [×j]→L[ℝ] F) →L[ℝ] (E [×j]→L[ℝ] C(K, F)) := by
  let L : C(K, E [×j]→L[ℝ] F) →ₗ[ℝ] (E [×j]→L[ℝ] C(K, F)) :=
    { toFun := pointwiseContinuousMultilinear
      map_add' := fun D₀ D₁ => by
        ext v θ
        rfl
      map_smul' := fun a D => by
        ext v θ
        rfl }
  exact L.mkContinuous 1 fun (D : C(K, E [×j]→L[ℝ] F)) => by
    change ‖pointwiseContinuousMultilinear (K := K) D‖ ≤ (1 : ℝ) * ‖D‖
    rw [one_mul]
    exact norm_pointwiseContinuousMultilinear_le (K := K) D

private theorem pointwiseContinuousMultilinearL_apply (j : ℕ)
    (D : C(K, E [×j]→L[ℝ] F)) (v : Fin j → E) (θ : K) :
    pointwiseContinuousMultilinearL j D v θ = D θ v :=
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] in
private theorem continuous_angularSection {S : Set E} {g : E → K → F}
    (h : ContinuousOn (fun z : E × K => g z.1 z.2) (S ×ˢ univ))
    {x : E} (hx : x ∈ S) : Continuous (g x) := by
  exact continuousOn_univ.mp <|
    h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hx, mem_univ _⟩)

private def continuousAngularFieldOn (S : Set E) (g : E → K → F)
    (hg : ∀ x ∈ S, Continuous (g x)) (x : E) : C(K, F) :=
  by
    classical
    exact if hx : x ∈ S then ⟨g x, hg x hx⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace K] in
private theorem continuousAngularFieldOn_apply {S : Set E} {g : E → K → F}
    (hg : ∀ x ∈ S, Continuous (g x)) {x : E} (hx : x ∈ S) (θ : K) :
    continuousAngularFieldOn S g hg x θ = g x θ := by
  simp only [continuousAngularFieldOn, dite_eq_left hx, ContinuousMap.coe_mk]

/-- Anglewise derivatives through order `m` that are jointly continuous in the
base and angle give derivatives in the uniform norm through the same order.
Evaluating a uniform-norm derivative at a fixed angle recovers the derivative
of the angular section at that angle. -/
theorem contDiffOn_continuousMap_of_pointwise_jets {S : Set E} (hS : IsOpen S)
    (f : E → C(K, F)) (m : ℕ)
    (hf : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ m (fun y => f y θ) x)
    (hjet : ∀ j ≤ m, ContinuousOn
      (fun z : E × K => iteratedFDeriv ℝ j (fun y => f y z.2) z.1) (S ×ˢ univ)) :
    ContDiffOn ℝ m f S ∧
      ∀ j ≤ m, ∀ x ∈ S, ∀ (v : Fin j → E) (θ : K),
        iteratedFDeriv ℝ j f x v θ = iteratedFDeriv ℝ j (fun y => f y θ) x v := by
  let J (j : ℕ) (x : E) (θ : K) := iteratedFDeriv ℝ j (fun y => f y θ) x
  let D (j : ℕ) (hj : j ≤ m) : E → C(K, E [×j]→L[ℝ] F) :=
    continuousAngularFieldOn S (J j) (fun _ hx => continuous_angularSection (hjet j hj) hx)
  have hD (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ S) (θ : K) :
      D j hj x θ = J j x θ :=
    continuousAngularFieldOn_apply _ hx θ
  have hDj (j : ℕ) (hj : j ≤ m) :
      ContinuousOn (fun z : E × K => D j hj z.1 z.2) (S ×ˢ univ) :=
    (hjet j hj).congr (fun z hz => hD j hj z.1 hz.1 z.2)
  let U (j : ℕ) (hj : j ≤ m) (x : E) := pointwiseContinuousMultilinearL j (D j hj x)
  have hU (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ S) (v : Fin j → E) (θ : K) :
      U j hj x v θ = J j x θ v := by
    rw [show U j hj x v θ = D j hj x θ v from pointwiseContinuousMultilinearL_apply ..,
      hD j hj x hx θ]
  have hStep (j : ℕ) (hj : j < m) (x : E) (hx : x ∈ S) :
      HasFDerivAt (U j hj.le)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) (C(K, F))
          (U (j + 1) (Nat.succ_le_of_lt hj) x)) x := by
    let R := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    let D' (y : E) : C(K, E →L[ℝ] (E [×j]→L[ℝ] F)) :=
      ⟨fun θ => R (D (j + 1) (Nat.succ_le_of_lt hj) y θ),
        R.continuous.comp (D (j + 1) (Nat.succ_le_of_lt hj) y).continuous⟩
    have hJoint : ContinuousOn (fun z : E × K => D' z.1 z.2) (S ×ˢ univ) :=
      R.continuous.comp_continuousOn (hDj (j + 1) (Nat.succ_le_of_lt hj))
    have hPointwise (y : E) (hy : y ∈ S) (θ : K) :
        HasFDerivAt (fun z => D j hj.le z θ) (D' y θ) y := by
      have hEq : D' y θ = fderiv ℝ (fun z => J j z θ) y := by
        change R (D (j + 1) (Nat.succ_le_of_lt hj) y θ) =
          fderiv ℝ (iteratedFDeriv ℝ j (fun z => f z θ)) y
        rw [hD (j + 1) (Nat.succ_le_of_lt hj) y hy θ, fderiv_iteratedFDeriv]
        rfl
      rw [hEq]
      apply ((hf y hy θ).differentiableAt_iteratedFDeriv
        (m := j) (Nat.cast_lt.mpr hj)).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds hy] with z hz using hD j hj.le z hz θ
    have hDeriv := hasFDerivAt_continuousMap_of_pointwise hS hx (D j hj.le) D' hJoint hPointwise
    have hpull := (pointwiseContinuousMultilinearL j).hasFDerivAt.comp x hDeriv
    have hL :
        (pointwiseContinuousMultilinearL j).comp (continuousMapPointwiseLinear (D' x)) =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) (C(K, F))
            (U (j + 1) (Nat.succ_le_of_lt hj) x) := by
      ext v w θ
      change pointwiseContinuousMultilinearL j (continuousMapPointwiseLinear (D' x) v) w θ =
        U (j + 1) (Nat.succ_le_of_lt hj) x (Fin.cons v w) θ
      rw [pointwiseContinuousMultilinearL_apply, continuousMapPointwiseLinear_apply,
        hU (j + 1) (Nat.succ_le_of_lt hj) x hx]
      change R (D (j + 1) (Nat.succ_le_of_lt hj) x θ) v w =
        J (j + 1) x θ (Fin.cons v w)
      rw [hD (j + 1) (Nat.succ_le_of_lt hj) x hx θ]
      rfl
    rw [← hL]
    exact hpull
  have hEq (j : ℕ) (hj : j ≤ m) : EqOn (iteratedFDeriv ℝ j f) (U j hj) S := by
    induction j with
    | zero =>
      intro x hx
      ext v θ
      rw [hU 0 hj x hx v θ]
      simp only [J, iteratedFDeriv_zero_apply]
    | succ j ih =>
      intro x hx
      have hj' : j < m := Nat.lt_of_succ_le hj
      have hNear : iteratedFDeriv ℝ j f =ᶠ[𝓝 x] U j hj'.le := by
        filter_upwards [hS.mem_nhds hx] with y hy using ih hj'.le hy
      have hd := (hStep j hj' x hx).congr_of_eventuallyEq hNear
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn hS.uniqueDiffOn).2 ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have hc := (pointwiseContinuousMultilinearL j).continuous.comp_continuousOn
      (ContinuousMap.continuousOn_of_continuousOn_uncurry (D j hj) (hDj j hj))
    exact hc.congr fun x hx => by
      rw [iteratedFDerivWithin_of_isOpen _ hS hx]
      exact hEq j hj hx
  · intro j hj x hx
    have hNear : iteratedFDerivWithin ℝ j f S =ᶠ[𝓝 x] U j hj.le := by
      filter_upwards [hS.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen _ hS hy]
      exact hEq j hj.le hy
    exact ((hStep j hj x hx).congr_of_eventuallyEq hNear).differentiableAt.differentiableWithinAt
  · intro j hj x hx v θ
    rw [hEq j hj hx, hU j hj x hx]

/-- A raw angular field with continuous pointwise jets of every order has a
smooth realization in the uniform norm on the chosen open base domain. -/
theorem exists_contDiffOn_continuousMap_of_pointwise_jets {S : Set E} (hS : IsOpen S)
    (g : E → K → F)
    (hg : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ ∞ (fun y => g y θ) x)
    (hjet : ∀ j : ℕ, ContinuousOn
      (fun z : E × K => iteratedFDeriv ℝ j (fun y => g y z.2) z.1) (S ×ˢ univ)) :
    ∃ f : E → C(K, F), ContDiffOn ℝ ∞ f S ∧ (∀ x ∈ S, ∀ θ, f x θ = g x θ) ∧
      ∀ (j : ℕ) (x : E), x ∈ S → ∀ (v : Fin j → E) (θ : K),
        iteratedFDeriv ℝ j f x v θ = iteratedFDeriv ℝ j (fun y => g y θ) x v := by
  have hzero : ContinuousOn (fun z : E × K => g z.1 z.2) (S ×ˢ univ) := by
    have hEval : Continuous (fun M : E [×0]→L[ℝ] F => M (fun i => Fin.elim0 i)) :=
      continuous_eval_const _
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      hEval.comp_continuousOn (hjet 0)
  let f := continuousAngularFieldOn S g (fun _ hx => continuous_angularSection hzero hx)
  have hf (x : E) (hx : x ∈ S) (θ : K) : f x θ = g x θ :=
    continuousAngularFieldOn_apply _ hx θ
  have hNear (x : E) (hx : x ∈ S) (θ : K) :
      (fun y => f y θ) =ᶠ[𝓝 x] (fun y => g y θ) := by
    filter_upwards [hS.mem_nhds hx] with y hy using hf y hy θ
  have hFj (m : ℕ) :
      ContDiffOn ℝ m f S ∧ ∀ j ≤ m, ∀ x ∈ S, ∀ (v : Fin j → E) (θ : K),
        iteratedFDeriv ℝ j f x v θ = iteratedFDeriv ℝ j (fun y => f y θ) x v := by
    apply contDiffOn_continuousMap_of_pointwise_jets hS f m
    · intro x hx θ
      exact ((hg x hx θ).of_le (by simp)).congr_of_eventuallyEq (hNear x hx θ)
    · intro j _
      apply (hjet j).congr
      intro z hz
      exact ((hNear z.1 hz.1 z.2).iteratedFDeriv ℝ j).eq_of_nhds
  refine ⟨f, contDiffOn_infty.mpr (fun m => (hFj m).1), hf, ?_⟩
  intro j x hx v θ
  rw [(hFj j).2 j le_rfl x hx v θ, ((hNear x hx θ).iteratedFDeriv ℝ j).eq_of_nhds]

/-- Pointwise operator estimates are estimates in the norm of a multilinear
map valued in the compact uniform space. -/
theorem norm_multilinearContinuousMap_le {j : ℕ}
    {L : E [×j]→L[ℝ] C(K, F)} {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ v θ, ‖L v θ‖ ≤ B * ∏ i, ‖v i‖) :
    ‖L‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  exact (ContinuousMap.norm_le _ (mul_nonneg hB
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 (hL v)

/-- Pointwise bounds on the derivative of a realized compact angular field
give the same bounds on its derivative in the uniform norm. -/
theorem norm_iteratedFDeriv_continuousMap_le {j : ℕ} {x : E}
    {f : E → C(K, F)} {g : E → K → F} {B : ℝ} (hB : 0 ≤ B)
    (heval : ∀ (v : Fin j → E) (θ : K),
      iteratedFDeriv ℝ j f x v θ = iteratedFDeriv ℝ j (fun y => g y θ) x v)
    (hjet : ∀ θ, ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  apply norm_multilinearContinuousMap_le hB
  intro v θ
  rw [heval]
  exact ((iteratedFDeriv ℝ j (fun y => g y θ) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hjet θ) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end

end Schauder.Analyticity
