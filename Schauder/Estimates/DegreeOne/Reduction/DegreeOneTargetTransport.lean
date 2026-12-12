import Schauder.Basic

namespace Schauder

open Filter Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

variable {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem dirDeriv_comp_isometry (e : E ≃ₗᵢ[ℝ] F) (u : Point n → E)
    (a : Point n) {p : Point n} (hu : DifferentiableAt ℝ u p) :
    dirDeriv a (e ∘ u) p = e (dirDeriv a u p) := by
  let L := e.toLinearIsometry.toContinuousLinearMap
  have h := (L.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
  exact congrArg (fun A : Point n →L[ℝ] F => A a) h

private theorem dirDeriv_dirDeriv_comp_isometry (e : E ≃ₗᵢ[ℝ] F) (u : Point n → E)
    (a b : Point n) {p : Point n} (hu : ContDiffAt ℝ 2 u p) :
    dirDeriv a (dirDeriv b (e ∘ u)) p = e (dirDeriv a (dirDeriv b u) p) := by
  have he : dirDeriv b (e ∘ u) =ᶠ[𝓝 p] e ∘ dirDeriv b u := by
    filter_upwards [hu.eventually (by decide)] with q hq
    exact dirDeriv_comp_isometry e u b (hq.differentiableAt (by decide))
  have hDu : DifferentiableAt ℝ (dirDeriv b u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by decide)
  calc
    _ = dirDeriv a (e ∘ dirDeriv b u) p := by
      unfold dirDeriv
      exact congrArg (fun A : Point n →L[ℝ] F => A a) he.fderiv_eq
    _ = _ := dirDeriv_comp_isometry e _ a hDu

private theorem degreeOneOp_comp_isometry (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) (u : Point n → E)
    {p : Point n} (hu : ContDiffAt ℝ 2 u p) :
    degreeOneOp k (e ∘ u) p = e (degreeOneOp k u p) := by
  simp only [degreeOneOp, dirDeriv_dirDeriv_comp_isometry e u _ _ hu,
    dirDeriv_comp_isometry e u _ (hu.differentiableAt (by decide)), map_add, map_smul, map_sum]

private theorem cylHolder_eq_of_on_isometry (e : E ≃ₗᵢ[ℝ] F) (α : ℝ≥0) (R : ℝ)
    {u : Point n → E} {v : Point n → F} (h : EqOn v (e ∘ u) (cylinder n R)) :
    cylHolder α R v = cylHolder α R u := by
  have h' (p : cylinder n R) : v p.val = e (u p.val) := h p.property
  simp only [cylHolder, cylSup, h', ← map_sub, LinearIsometryEquiv.norm_map]

private theorem has_spine_value_zero_of_on_isometry (e : E ≃ₗᵢ[ℝ] F) (R : ℝ)
    {u : Point n → E} {v : Point n → F} {y : Vec n}
    (heq : EqOn v (e ∘ u) (cylinder n R)) (h : has_spine_value R v y 0) :
    has_spine_value R u y 0 := by
  have h' : has_spine_value R (e ∘ u) y 0 := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := cylinder n R) (a := (0, y))] with p hp
    exact heq hp
  have hinv : Tendsto e.symm (𝓝 (0 : F)) (𝓝 (e.symm 0)) :=
    e.symm.continuous.continuousAt
  simpa only [has_spine_value, Function.comp_def, LinearIsometryEquiv.symm_apply_apply, map_zero]
    using hinv.comp h'

/-- A dimension-independent estimate for Euclidean targets yields the same
degree-one proposition for all finite-dimensional real inner product spaces. -/
theorem degree_one_proposition_of_euclidean
    (h : ∀ (k n : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ n)
      (α : ℝ≥0) (_ : 0 < α) (_ : α < 1),
      ∃ C : ℝ≥0, ∀ (d : ℕ) (z f : Point n → Vec d),
        ContDiffOn ℝ 2 z (cylinder n 1) →
        cylSup 1 z < ⊤ →
        cylHolder α 1 f < ⊤ →
        (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
        degree_one_weak k z f →
        let R : ℝ := 1 / 2
        let B : Set (Vec n) := Metric.ball 0 R
        let rDz := fun p : Point n => p.1 • cylGradient z p
        let rSqHess := fun p : Point n => p.1 • weightedHessian z p
        (∀ y ∈ B, has_spine_value 1 f y 0) ∧
        (cylHolder α R z + cylHolder α R rDz + cylHolder α R rSqHess ≤
          (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 (fun p : Point n => p.1 • z p))) ∧
        (∀ y ∈ B, has_spine_value R rDz y 0) ∧
        (∀ y ∈ B, has_spine_value R rSqHess y 0)) :
    proposition_4_3 := by
  intro k n hk hn α hα hα₁
  obtain ⟨C, hC⟩ := h k n hk hn α hα hα₁
  refine ⟨C, ?_⟩
  intro V _ _ _ z f hz hzSup hf hEq hw R B rDz rSqHess
  let d : ℕ := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] Vec d := (stdOrthonormalBasis ℝ V).repr
  let z' : Point n → Vec d := e ∘ z
  let f' : Point n → Vec d := e ∘ f
  let e₁ : (PiLp 2 fun _ : Fin (n + 1) => V) ≃ₗᵢ[ℝ]
      (PiLp 2 fun _ : Fin (n + 1) => Vec d) :=
    LinearIsometryEquiv.piLpCongrRight 2 (fun _ => e)
  let e₂ : (PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => V) ≃ₗᵢ[ℝ]
      (PiLp 2 fun _ : Fin (n + 1) => PiLp 2 fun _ : Fin (n + 1) => Vec d) :=
    LinearIsometryEquiv.piLpCongrRight 2 (fun _ => e₁)
  let rDz' := fun p : Point n => p.1 • cylGradient z' p
  let rSqHess' := fun p : Point n => p.1 • weightedHessian z' p
  have hOpen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hR : R ≤ 1 := by norm_num [R]
  have hRsub : cylinder n R ⊆ cylinder n 1 :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  have hz' : ContDiffOn ℝ 2 z' (cylinder n 1) :=
    e.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hz
  have hzSup' : cylSup 1 z' < ⊤ := by
    simpa only [cylSup, z', Function.comp_apply, LinearIsometryEquiv.norm_map] using hzSup
  have hfEq := cylHolder_eq_of_on_isometry e α 1 (u := f) (v := f') (fun _ _ => rfl)
  have hf' : cylHolder α 1 f' < ⊤ := hfEq.trans_lt hf
  have hEq' (p : Point n) (hp : p ∈ cylinder n 1) :
      degreeOneOp k z' p = (p.1 ^ 2)⁻¹ • f' p := by
    rw [show z' = e ∘ z from rfl, degreeOneOp_comp_isometry e k z
      (hz.contDiffAt (hOpen.mem_nhds hp)), hEq p hp, map_smul]
    rfl
  have hw' : degree_one_weak k z' f' := by
    intro φ hφ L
    exact hw φ hφ (L.comp e.toLinearIsometry.toContinuousLinearMap)
  obtain ⟨hF, hEst, hD₁, hD₂⟩ := hC d z' f' hz' hzSup' hf' hEq' hw'
  have hGrad : EqOn rDz' (e₁ ∘ rDz) (cylinder n R) := by
    intro p hp
    have hzAt := hz.contDiffAt (hOpen.mem_nhds (hRsub hp))
    have hh : cylGradient z' p = e₁ (cylGradient z p) := by
      ext i : 1
      exact dirDeriv_comp_isometry e z (coordDir n i) (hzAt.differentiableAt (by decide))
    change p.1 • cylGradient z' p = e₁ (p.1 • cylGradient z p)
    rw [hh, map_smul]
  have hHess : EqOn rSqHess' (e₂ ∘ rSqHess) (cylinder n R) := by
    intro p hp
    have hzAt := hz.contDiffAt (hOpen.mem_nhds (hRsub hp))
    have hh : weightedHessian z' p = e₂ (weightedHessian z p) := by
      ext i j : 2
      change p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) (e ∘ z)) p =
        e (p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) p)
      rw [dirDeriv_dirDeriv_comp_isometry e z _ _ hzAt, map_smul]
    change p.1 • weightedHessian z' p = e₂ (p.1 • weightedHessian z p)
    rw [hh, map_smul]
  have hWeightedSup : cylSup 1 (fun p : Point n => p.1 • z' p) =
      cylSup 1 (fun p : Point n => p.1 • z p) := by
    simp only [cylSup, z', Function.comp_apply, ← map_smul, LinearIsometryEquiv.norm_map]
  have hZEq := cylHolder_eq_of_on_isometry e α R (u := z) (v := z') (fun _ _ => rfl)
  change cylHolder α R z' + cylHolder α R rDz' + cylHolder α R rSqHess' ≤
    (C : ℝ≥0∞) * (cylHolder α 1 f' + cylSup 1 (fun p : Point n => p.1 • z' p)) at hEst
  rw [hZEq, cylHolder_eq_of_on_isometry e₁ α R hGrad, cylHolder_eq_of_on_isometry e₂ α R hHess,
    hfEq, hWeightedSup] at hEst
  exact ⟨fun y hy => has_spine_value_zero_of_on_isometry e 1 (fun _ _ => rfl) (hF y hy),
    hEst, fun y hy => has_spine_value_zero_of_on_isometry e₁ R hGrad (hD₁ y hy),
    fun y hy => has_spine_value_zero_of_on_isometry e₂ R hHess (hD₂ y hy)⟩

end Schauder
