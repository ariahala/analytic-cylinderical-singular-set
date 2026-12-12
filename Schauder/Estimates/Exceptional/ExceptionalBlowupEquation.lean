import Schauder.Estimates.Exceptional.ExceptionalBlowupGeometry
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLifting

/-! Invariance of the scalar exceptional equation under spine dilations. -/

namespace Schauder

open scoped Topology

private theorem exceptionalBlowupMap_affine {n : ℕ} (p : Point n) :
    exceptionalBlowupMap p = fun y => (0, p.2) + p.1 • y := by
  funext y
  change (p.1 * y.1, p.2 + p.1 • y.2) = (0 + p.1 * y.1, p.2 + p.1 • y.2)
  rw [zero_add]

private theorem exceptionalBlowupMap_hasFDerivAt {n : ℕ} (p x : Point n) :
    HasFDerivAt (exceptionalBlowupMap p) (p.1 • ContinuousLinearMap.id ℝ (Point n)) x := by
  rw [exceptionalBlowupMap_affine]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul p.1).const_add (0, p.2)

private theorem dirDeriv_exceptionalBlowupMap {n : ℕ} (p x v : Point n)
    {q : Point n → ℝ} (hq : DifferentiableAt ℝ q (exceptionalBlowupMap p x)) :
    dirDeriv v (q ∘ exceptionalBlowupMap p) x = p.1 * dirDeriv v q (exceptionalBlowupMap p x) := by
  unfold dirDeriv
  rw [(hq.hasFDerivAt.comp x (exceptionalBlowupMap_hasFDerivAt p x)).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

private theorem dirDeriv_dirDeriv_exceptionalBlowupMap {n : ℕ} (p x v w : Point n)
    {q : Point n → ℝ} (hq : ContDiffAt ℝ 2 q (exceptionalBlowupMap p x)) :
    dirDeriv v (dirDeriv w (q ∘ exceptionalBlowupMap p)) x =
      p.1 ^ 2 * dirDeriv v (dirDeriv w q) (exceptionalBlowupMap p x) := by
  let T := exceptionalBlowupMap p
  have hT := exceptionalBlowupMap_hasFDerivAt p x
  have hnear : dirDeriv w (q ∘ T) =ᶠ[𝓝 x] fun y => p.1 * dirDeriv w q (T y) :=
    (hT.continuousAt.eventually (hq.eventually (by decide))).mono fun y hy =>
      dirDeriv_exceptionalBlowupMap p y w (hy.differentiableAt (by decide))
  have hD : DifferentiableAt ℝ (dirDeriv w q) (T x) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have hDT : DifferentiableAt ℝ (dirDeriv w q ∘ T) x := hD.comp x hT.differentiableAt
  calc
    _ = p.1 * dirDeriv v (dirDeriv w q ∘ T) x := by
      change fderiv ℝ (dirDeriv w (q ∘ T)) x v = _
      rw [hnear.fderiv_eq]
      change fderiv ℝ (p.1 • (dirDeriv w q ∘ T)) x v = _
      rw [fderiv_const_smul hDT, smul_apply, smul_eq_mul, dirDeriv]
    _ = _ := by rw [dirDeriv_exceptionalBlowupMap p x v hD, pow_two, mul_assoc]

/-- The base operator commutes with dilation about a spine point. -/
theorem normalizedSuperlinearBase_exceptionalBlowupMap {n k : ℕ} {p x : Point n}
    {q : Point n → ℝ} (hq : ContDiffAt ℝ 2 q (exceptionalBlowupMap p x)) :
    normalizedSuperlinearBase k (q ∘ exceptionalBlowupMap p) x =
      normalizedSuperlinearBase k q (exceptionalBlowupMap p x) := by
  simp only [normalizedSuperlinearBase, dirDeriv_dirDeriv_exceptionalBlowupMap p x _ _ hq,
    dirDeriv_exceptionalBlowupMap p x _ (hq.differentiableAt (by decide)), smul_eq_mul,
    ← Finset.mul_sum, exceptionalBlowupMap]
  ring

/-- If `q` solves the scalar exceptional equation, the rescaled profile
divided by an amplitude solves it with the rescaled, divided source. -/
theorem exceptionalBlowup_normalized_equation {n k : ℕ} {p x : Point n}
    {q f : Point n → ℝ} (a : ℝ) (hq : ContDiffAt ℝ 2 q (exceptionalBlowupMap p x)) (c : ℝ)
    (heq : normalizedSuperlinearBase k q (exceptionalBlowupMap p x) +
      c * q (exceptionalBlowupMap p x) = f (exceptionalBlowupMap p x)) :
    let u := fun y => q (exceptionalBlowupMap p y) / a
    normalizedSuperlinearBase k u x + c * u x = f (exceptionalBlowupMap p x) / a := by
  intro u
  let T := exceptionalBlowupMap p
  let A : ℝ →L[ℝ] ℝ := a⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hT : ContDiffAt ℝ 2 T x := by
    change ContDiffAt ℝ 2 (exceptionalBlowupMap p) x
    rw [exceptionalBlowupMap_affine]
    exact (contDiff_const.add (contDiff_id.const_smul p.1)).contDiffAt
  have hu : u = A ∘ (q ∘ T) := by
    funext y
    exact div_eq_inv_mul _ _
  rw [hu, normalizedSuperlinearBase_comp_clm A k (hq.comp x hT),
    normalizedSuperlinearBase_exceptionalBlowupMap hq]
  change a⁻¹ * normalizedSuperlinearBase k q (T x) + c * (a⁻¹ * q (T x)) = f (T x) / a
  rw [div_eq_inv_mul, ← heq]
  ring

end Schauder
