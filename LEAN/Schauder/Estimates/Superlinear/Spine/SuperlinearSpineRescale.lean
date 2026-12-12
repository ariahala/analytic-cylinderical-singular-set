import Schauder.Estimates.Superlinear.Spine.SuperlinearTentCalculus

/-! Rescaling the normalized equation to fixed balls at the spine. -/

namespace Schauder

open TauCeti
open scoped ContDiff Laplacian InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_spine_rescale_apply {q : V → E} {p x : V} {ρ : ℝ}
    (hq : DifferentiableAt ℝ q (p + ρ • x)) (v : V) :
    fderiv ℝ (fun y => q (p + ρ • y)) x v = ρ • fderiv ℝ q (p + ρ • x) v := by
  have hT : HasFDerivAt (fun y : V => p + ρ • y) (ρ • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul ρ).const_add p
  change fderiv ℝ (q ∘ fun y => p + ρ • y) x v = _
  rw [(hq.hasFDerivAt.comp x hT).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul]

/-- Second directional derivatives acquire two powers of the center radius. -/
theorem fderiv_fderiv_spine_rescale_apply {q : V → E} {p x : V} {ρ : ℝ}
    (hq : ContDiffAt ℝ 2 q (p + ρ • x)) (v w : V) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => q (p + ρ • z)) y w) x v =
      ρ ^ 2 • fderiv ℝ (fun y => fderiv ℝ q y w) (p + ρ • x) v := by
  let T := fun y : V => p + ρ • y
  have hT : Continuous T := continuous_const.add (continuous_id.const_smul ρ)
  have hq' : ∀ᶠ y in nhds (T x), ContDiffAt ℝ 2 q y :=
    hq.eventually (by norm_num)
  have hnear : (fun y => fderiv ℝ (fun z => q (T z)) y w) =ᶠ[nhds x]
      fun y => ρ • fderiv ℝ q (T y) w :=
    ((hT.continuousAt (x := x)).eventually hq').mono fun y hy =>
      fderiv_spine_rescale_apply (hy.differentiableAt (by norm_num)) w
  have hD : DifferentiableAt ℝ (fun y => fderiv ℝ q y w) (T x) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hD' : DifferentiableAt ℝ (fun y => fderiv ℝ q (T y) w) x :=
    hD.comp x ((differentiableAt_const p).add (differentiableAt_id.const_smul ρ))
  change fderiv ℝ (fun y => fderiv ℝ (fun z => q (T z)) y w) x v = _
  rw [hnear.fderiv_eq, fderiv_fun_const_smul hD' ρ, ContinuousLinearMap.smul_apply]
  change ρ • fderiv ℝ (fun y => fderiv ℝ q (p + ρ • y) w) x v = _
  rw [fderiv_spine_rescale_apply hD, smul_smul, pow_two]

/-- The rescaled equation on the fixed balls has angular coefficient
(1 + ⟪e, x⟫)⁻² and drift coefficient (k + 1) / (1 + ⟪e, x⟫). -/
theorem superlinear_spine_rescaled_equation {q f Aq : V → E} {p x e : V} {k ρ : ℝ}
    (hp : superlinearRadius e p = ρ)
    (hr : 0 < superlinearRadius e (p + ρ • x))
    (hq : DifferentiableAt ℝ q (p + ρ • x))
    (heq : let y := p + ρ • x
      superlinearRadius e y ^ 2 • Δ q y +
        fderiv ℝ q y (((k + 1) * superlinearRadius e y) • e) = f y + Aq y) :
    let y := p + ρ • x
    let u := fun z => q (p + ρ • z)
    let R := 1 + superlinearRadius e x
    Δ u x + ((k + 1) / R) • fderiv ℝ u x e - (R ^ 2)⁻¹ • Aq y =
      (R ^ 2)⁻¹ • f y := by
  dsimp only at heq ⊢
  let R := 1 + superlinearRadius e x
  let y := p + ρ • x
  have hry : superlinearRadius e y = ρ * R := by
    change ⟪e, p + ρ • x⟫_ℝ = ρ * (1 + ⟪e, x⟫_ℝ)
    rw [inner_add_right, real_inner_smul_right, show ⟪e, p⟫_ℝ = ρ from hp]
    ring
  have hR : R ≠ 0 := by
    intro he
    rw [show p + ρ • x = y from rfl, hry, he, mul_zero] at hr
    exact (lt_irrefl 0) hr
  have hΔ : Δ (fun z => q (p + ρ • z)) x = ρ ^ 2 • Δ q y := by
    have h : (fun z => q (p + ρ • z)) = fun z => (fun t => q (t + p)) (ρ • z) := by
      funext z
      rw [add_comm]
    rw [h]
    calc
      _ = ρ ^ 2 • Δ (fun t => q (t + p)) (ρ • x) :=
        congrFun (laplacian_comp_smul_right ρ (fun t => q (t + p))) x
      _ = _ := by
        rw [laplacian_comp_add_right]
        change ρ ^ 2 • Δ q (ρ • x + p) = _
        rw [add_comm]
  have h1 : (R ^ 2)⁻¹ * superlinearRadius e y ^ 2 = ρ ^ 2 := by
    rw [hry]
    field_simp [hR]
  have h2 : (R ^ 2)⁻¹ * ((k + 1) * superlinearRadius e y) = ((k + 1) / R) * ρ := by
    rw [hry]
    field_simp [hR]
  change Δ (fun z => q (p + ρ • z)) x + ((k + 1) / R) •
      fderiv ℝ (fun z => q (p + ρ • z)) x e - (R ^ 2)⁻¹ • Aq y = (R ^ 2)⁻¹ • f y
  rw [hΔ, fderiv_spine_rescale_apply hq, smul_smul, ← h1, ← h2,
    ← smul_smul, ← smul_smul, ← map_smul, ← smul_add, ← smul_sub]
  change (R ^ 2)⁻¹ • (superlinearRadius e y ^ 2 • Δ q y +
      fderiv ℝ q y (((k + 1) * superlinearRadius e y) • e) - Aq y) = _
  rw [heq, add_sub_cancel_right]

end

end Schauder
