import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionJetComposition
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeImplicitDerivativeEstimate

/-! # Sharp absolute Hölder bounds on an implicit graph -/

namespace Schauder.Analyticity

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 800000 in
/-- A zero graph of a finite `C^{m+1,γ}` residual has a bound at the same order on a
convex chart. The constant uses the residual bound, the coercivity of its unknown
partial derivative, and the range bound for the zeroth derivative of the graph.
Differentiating the equation gives a linear operator equation for the entire derivative
of the graph, whose sharp Hölder estimate supplies its top two-point seminorm. -/
theorem exists_implicitGraph_holderBound_finite (m : ℕ) (M K V : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {U : Set (E × X)} {F : E × X → Y} {g : E → X} {γ : ℝ},
      IsOpen S → Convex ℝ S → Convex ℝ U → MapsTo (fun p ↦ (p,g p)) S U → 0 ≤ γ → γ ≤ 1 →
      (∀ z ∈ U, ContDiffAt ℝ (m + 1 : ℕ) F z) → HorizontalHolderBound U F (m + 1) γ M →
      (∀ p ∈ S, ContDiffAt ℝ (m + 1 : ℕ) g p) → (∀ p ∈ S, F (p,g p) = 0) →
      (∀ p ∈ S, ∀ v : X, ‖v‖ ≤ K * ‖fderiv ℝ F (p,g p) (0,v)‖) →
      (∀ p ∈ S, ‖g p‖ ≤ V) → HorizontalHolderBound S g (m + 1) γ C := by
  let R := E × X →L[ℝ] Y
  let D := E →L[ℝ] X
  let Q := E →L[ℝ] Y
  let _ : NormedAddCommGroup R := inferInstanceAs (NormedAddCommGroup (E × X →L[ℝ] Y))
  let _ : NormedSpace ℝ R := inferInstanceAs (NormedSpace ℝ (E × X →L[ℝ] Y))
  let _ : NormedAddCommGroup D := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] X))
  let _ : NormedSpace ℝ D := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] X))
  let _ : NormedAddCommGroup Q := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] Y))
  let _ : NormedSpace ℝ Q := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] Y))
  let _ : NormedAddCommGroup (D →L[ℝ] Q) := inferInstance
  let _ : NormedSpace ℝ (D →L[ℝ] Q) := inferInstance
  let Ax : R →L[ℝ] (D →L[ℝ] Q) := (compL ℝ E X Y).comp ((compL ℝ X (E × X) Y).flip (inr ℝ E X))
  let Bx : R →L[ℝ] Q := -((compL ℝ E (E × X) Y).flip (inl ℝ E X))
  obtain ⟨B, hB, hjets⟩ := exists_implicitGraph_jetBound_finite (E := E) (X := X) (Y := Y)
    (m+1) M K hM hK
  obtain ⟨C, hC, hcomp⟩ := exists_composition_holderBound (E := E) (X := E × X) (Y := R)
    m (max 1 B) (le_max_left ..)
  obtain ⟨L, hL, hsolve⟩ := exists_implicitVariation_holderBound (E := E)
    (X := D) (Y := Q) m K (‖Ax‖ * (C*M)) hK (mul_nonneg (norm_nonneg _) (mul_nonneg hC hM))
  let T := L * (‖Bx‖ * (C * M))
  refine ⟨max V (max B T), hV.trans (le_max_left ..), ?_⟩
  intro S U F g γ hSo hS hU hmap hγ hγ₁ hF hFJ hg hzero hlower hbound
  let G := fun p ↦ (p, g p)
  let H : E → R := fderiv ℝ F ∘ G
  have hm : (m : ℕ∞ω) ≤ (m+1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ m)
  have hzero' (p : E) (hp : p ∈ S) : ∀ᶠ q in 𝓝 p, F (q,g q) = 0 := by
    filter_upwards [hSo.mem_nhds hp] with q hq using hzero q hq
  have h₁ (p : E) (hp : p ∈ S) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m+1) :
      ‖iteratedFDeriv ℝ j g p‖ ≤ B :=
    hjets F g p (hF _ (hmap hp)) (hg p hp) (hzero' p hp)
      (by simpa only [norm_iteratedFDeriv_one] using hFJ.1 1 (by omega) _ (hmap hp))
      (hlower p hp) (fun k _ hk ↦ hFJ.1 k hk _ (hmap hp)) j hj hjm
  have hG (p : E) (hp : p ∈ S) : ContDiffAt ℝ (m+1 : ℕ) G p := contDiffAt_id.prodMk (hg p hp)
  have hDF (z : E × X) (hz : z ∈ U) : ContDiffAt ℝ m (fderiv ℝ F) z :=
    (hF z hz).fderiv_right (by simp)
  have hH (p : E) (hp : p ∈ S) : ContDiffAt ℝ m H p := (hDF _ (hmap hp)).comp p ((hG p hp).of_le hm)
  have hGJ (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m+1) (p : E) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j G p‖ ≤ max 1 B := by
    rw [iteratedFDeriv_prodMk (f := fun x : E ↦ x) contDiffAt_id (hg p hp) (Nat.cast_le.mpr hjm),
      ContinuousMultilinearMap.opNorm_prod]
    apply max_le_max _ (h₁ p hp j hj hjm)
    change ‖iteratedFDeriv ℝ j (ContinuousLinearMap.id ℝ E) p‖ ≤ 1
    rcases hj.eq_or_lt with rfl | hj
    · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_linear_of_two_le _ _ hj, norm_zero]
      exact zero_le_one
  have hHJ : HorizontalHolderBound S H m γ (C*M) := hcomp hS hU hmap hM hγ hγ₁ hDF hG hGJ hFJ.fderiv
  have hEq (p : E) (hp : p ∈ S) :
      ∀ᶠ q in 𝓝 p, Ax (H q) (fderiv ℝ g q) = Bx (H q) := by
    filter_upwards [hSo.mem_nhds hp] with q hq
    exact implicitGraph_fderiv_right_comp_eq_neg_left
      ((hF _ (hmap hq)).differentiableAt (by simp)).hasFDerivAt
      ((hg q hq).differentiableAt (by simp)).hasFDerivAt (hzero' q hq)
  have hlow (p : E) (hp : p ∈ S) (v : D) : ‖v‖ ≤ K * ‖Ax (H p) v‖ := by
    apply opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _))
    intro x
    exact (hlower p hp (v x)).trans ((mul_le_mul_of_nonneg_left ((Ax (H p) v).le_opNorm x) hK).trans_eq
      (mul_assoc ..).symm)
  have hvar : HorizontalHolderBound S (fderiv ℝ g) m γ T :=
    hsolve hS hγ hγ₁ (mul_nonneg (norm_nonneg Bx) (mul_nonneg hC hM))
      (fun p hp ↦ Ax.contDiff.contDiffAt.comp p (hH p hp)) (fun p hp ↦ (hg p hp).fderiv_right (by simp))
      (fun p hp ↦ Bx.contDiff.contDiffAt.comp p (hH p hp)) hEq hlow
      (hHJ.linear_comp hH Ax) (hHJ.linear_comp hH Bx)
  refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using (hbound p hp).trans (le_max_left V (max B T))
    | succ j => exact (h₁ p hp _ (by omega) hj).trans ((le_max_left ..).trans (le_max_right ..))
  · have htop : ‖iteratedFDeriv ℝ (m+1) g p - iteratedFDeriv ℝ (m+1) g q‖ ≤ T * dist p q ^ γ := by
      simpa only [← dist_eq_norm, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.dist_map] using hvar.2 p hp q hq
    exact htop.trans (mul_le_mul_of_nonneg_right ((le_max_right B T).trans (le_max_right ..)) (by positivity))

end Schauder.Analyticity
