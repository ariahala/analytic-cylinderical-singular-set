import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedJacobiSplit
import Schauder.Estimates.Exceptional.ExceptionalNormalizedEquation
import Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection

/-! Cylinder estimates and the normalized Jacobi equation under angular projection. -/

namespace Schauder

open Set Filter
open scoped ContDiff NNReal ENNReal Topology

open private dirDeriv_eqOn_of_eqOn from Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection
open private rSqCylHessian_comp_clm from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {l d n : ℕ} {Γ : Set (Vec d)}

theorem cylSup_comp_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {B : ℝ≥0} (hA : ‖A‖ ≤ B) (R : ℝ) (q : Point n → E) :
    cylSup R (A ∘ q) ≤ (B : ℝ≥0∞) * cylSup R q := by
  unfold cylSup
  rw [ENNReal.mul_iSup]
  refine iSup_le fun p => le_iSup_of_le p ?_
  calc
    _ ≤ ENNReal.ofReal ((B : ℝ) * ‖q p‖) :=
      ENNReal.ofReal_le_ofReal (A.le_of_opNorm_le hA (q p))
    _ = _ := by rw [ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_coe_nnreal]

theorem cylSup_radial_smul_comp_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {B : ℝ≥0} (hA : ‖A‖ ≤ B) (R : ℝ)
    (q : Point n → E) :
    cylSup R (fun p => p.1 • (A ∘ q) p) ≤
      (B : ℝ≥0∞) * cylSup R (fun p => p.1 • q p) := by
  have hEq : (fun p : Point n => p.1 • (A ∘ q) p) = A ∘ (fun p => p.1 • q p) := by
    funext p
    exact (map_smul A p.1 (q p)).symm
  rw [hEq]
  exact cylSup_comp_clm_le A hA R (fun p => p.1 • q p)

private theorem translationOp_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {D : Set (Point n)} (hD : IsOpen D) {z w : Point n → E}
    (heq : EqOn z w D) {p : Point n} (hp : p ∈ D) :
    translationOp k z p = translationOp k w p := by
  have hD₁ (a : Point n) := dirDeriv_eqOn_of_eqOn hD heq a
  have hD₂ (a : Point n) := dirDeriv_eqOn_of_eqOn hD (hD₁ a) a
  simp only [translationOp, hD₁ _ hp, hD₂ _ hp]

/-- Normalizing the fixed-domain height and subtracting the degree-one shift
gives the equation used by the two high-mode estimates. -/
theorem minimalFixed_normalized_shifted_graph (A : LinkAtlas l Γ) (k : ℕ) {s : ℕ}
    {z f : Point n → LinkSobolev A s}
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • z p) (cylinder n 1))
    {p : Point n} (hp : p ∈ cylinder n 1) {u : LinkSobolev A (s + 2)}
    (hu : agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • z p))
    (h : has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
      (p.1 • translationOp k z p - f p)) :
    has_shifted_jacobi_image A k s u
      (normalizedSuperlinearBase k (fun p => p.1⁻¹ • z p) p - f p) := by
  let q : Point n → LinkSobolev A s := fun p => p.1⁻¹ • z p
  let D := cylinder n 1
  have hD : IsOpen D := isOpen_Ioo.prod Metric.isOpen_ball
  have hz : EqOn z (fun p => p.1 • q p) D := by
    intro x hx
    have hr : x.1 ≠ 0 := (show 0 < x.1 from hx.1.1).ne'
    change z x = x.1 • x.1⁻¹ • z x
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hp' : p.1 ≠ 0 := (show 0 < p.1 from hp.1.1).ne'
  have hr := radial_smul_translationOp_sub_eq_normalizedSuperlinearBase k hp'
    (hq.contDiffAt (hD.mem_nhds hp))
  have hJ := has_jacobi_value_sub_shift A ((k : ℝ) - 1)
    (show 2 ≤ s + 2 by omega) (show s ≤ s + 2 by omega) h
  rw [(agrees_at_lower_order_iff A _ _ _).1 hu,
    translationOp_eq_of_eqOn k hD hz hp, sub_right_comm, hr] at hJ
  exact hJ

/-- The weighted Hessians of complementary bounded projections add up
to the original weighted Hessian on the cylinder. -/
theorem rSqCylHessian_complementary_clm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) {q : Point n → E} {p : Point n} (hq : ContDiffAt ℝ 2 q p) :
    rSqCylHessian ((ContinuousLinearMap.id ℝ E - P) ∘ q) p +
      rSqCylHessian (P ∘ q) p = rSqCylHessian q p := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply, PiLp.add_apply, rSqCylHessian_comp_clm _ hq,
    rSqCylHessian_comp_clm _ hq, sub_apply, ContinuousLinearMap.id_apply,
    sub_add_cancel]

/-- The unshifted fixed-domain graph projects to both high-mode equations. -/
theorem minimalFixed_projected_graph (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
    (k : ℕ) (U : I → SmoothNormalSection A) (μ : I → ℝ)
    (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    {s : ℕ} (hs₂ : 2 ≤ s) {z f : Point n → LinkSobolev A s}
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • z p) (cylinder n 1))
    {p : Point n} (hp : p ∈ cylinder n 1) {u : LinkSobolev A (s + 2)}
    (hu : agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • z p))
    (hJ : has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
      (p.1 • translationOp k z p - f p)) :
    let q := fun x : Point n => x.1⁻¹ • z x
    let P := finiteLinkModeProjection A hsphere U s
    let S := ContinuousLinearMap.id ℝ (LinkSobolev A s) - P
    has_shifted_jacobi_value A k hs₂ ((P ∘ q) p)
      (normalizedSuperlinearBase k (P ∘ q) p - (P ∘ f) p) ∧
    ∃ w : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) w ((S ∘ q) p) ∧
      has_shifted_jacobi_image A k s w
        (normalizedSuperlinearBase k (S ∘ q) p - (S ∘ f) p) := by
  intro q P S
  have hdom : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  let L := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let Pu := finiteLinkModeProjection A hsphere U (s + 2) u
  let v := normalizedSuperlinearBase k q p - f p
  have hshift : has_shifted_jacobi_image A k s u v :=
    minimalFixed_normalized_shifted_graph A k hq hp hu hJ
  have hL : L u = q p := (agrees_at_lower_order_iff A _ _ _).1 hu
  have hLe : L Pu = (P ∘ q) p := by
    rw [show L Pu = P (L u) from lowerLinkSobolevCLM_finiteLinkModeProjection A hsphere U _ u]
    simp only [hL, Function.comp_apply]
  have hImage (T : LinkSobolev A s →L[ℝ] LinkSobolev A s) :
      T v = normalizedSuperlinearBase k (T ∘ q) p - (T ∘ f) p := by
    rw [normalizedSuperlinearBase_comp_clm T k (hq.contDiffAt (hdom.mem_nhds hp))]
    exact map_sub T _ _
  have hEx : has_shifted_jacobi_image A k s Pu (P v) :=
    finiteLinkModeProjection_has_shiftedJacobi_value A hsphere k U μ hU
      (show 2 ≤ s + 2 by omega) hshift
  have hSu : has_shifted_jacobi_image A k s (u - Pu) (S v) :=
    has_jacobi_value_sub A ((k : ℝ) - 1) (show 2 ≤ s + 2 by omega) hshift hEx
  refine ⟨?_, u - Pu, ?_, by rw [← hImage S]; exact hSu⟩
  · have hLow := (has_jacobi_value_lower_input A ((k : ℝ) - 1)
      (show s ≤ s + 2 by omega) hs₂ Pu (P v)).2 hEx
    change has_shifted_jacobi_value A k hs₂ (L Pu) (P v) at hLow
    rwa [hLe, hImage P] at hLow
  · apply (agrees_at_lower_order_iff A _ _ _).2
    change L (u - Pu) = q p - P (q p)
    simp only [map_sub, hL, hLe, Function.comp_apply]

end Schauder
