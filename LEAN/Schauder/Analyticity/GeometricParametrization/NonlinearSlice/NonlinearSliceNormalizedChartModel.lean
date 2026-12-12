import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeDerivativeStability

/-! # The fixed-trial chart-base derivative of the model intersection -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Insert radius, angle, and axial velocities while holding both trials fixed. -/
noncomputable def unitAnnulusChartBaseArgsL (B : Type*) (l d n : ℕ)
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (ℝ × Vec l × Vec n) →L[ℝ] UnitAnnulusSliceParameters B l d n :=
  let W := ℝ × Vec l × Vec n
  let tail := snd ℝ ℝ (Vec l × Vec n)
  let p := (fst ℝ (Vec l) (Vec n)).comp tail
  let y := (snd ℝ (Vec l) (Vec n)).comp tail
  (0 : W →L[ℝ] Vec d).prod (((0 : W →L[ℝ] B).prod p).prod ((fst ℝ ℝ (Vec l × Vec n)).prod y))

@[simp]
theorem unitAnnulusChartBaseArgsL_apply (w : ℝ × Vec l × Vec n) :
    unitAnnulusChartBaseArgsL B l d n w = (0, (0, w.2.1), w.1, w.2.2) :=
  rfl

theorem norm_unitAnnulusChartBaseArgsL_le_one :
    ‖unitAnnulusChartBaseArgsL B l d n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [unitAnnulusChartBaseArgsL_apply]
  simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w.2.1),
    max_eq_right (le_trans (norm_nonneg w.2.1) (le_max_left _ _)), one_mul, le_refl,
    max_left_comm]

/-- The unperturbed raw intersection retains radius and angle and has zero
normal coordinate. -/
noncomputable def unitAnnulusChartModelRootL (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (n : ℕ) :
    (ℝ × Vec l × Vec n) →L[ℝ] UnitAnnulusSliceUnknowns A i p₀ :=
  let W := ℝ × Vec l × Vec n
  let p := (fst ℝ (Vec l) (Vec n)).comp (snd ℝ ℝ (Vec l × Vec n))
  (fst ℝ ℝ (Vec l × Vec n)).prod (p.prod (0 : W →L[ℝ] sphericalNormalFiber Γ (A.param i p₀)))

@[simp]
theorem unitAnnulusChartModelRootL_apply (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (w : ℝ × Vec l × Vec n) :
    unitAnnulusChartModelRootL A i p₀ n w = (w.1, w.2.1, 0) :=
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 75000 in
/-- The implicit derivative predicted by the model residual agrees with the
explicit raw model root on base directions at fixed zero trial parameters. -/
theorem unitAnnulusModelImplicitDerivative_comp_chartBaseArgsL
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (hΘ₀ : ∀ p ∈ (A.param i).source, Θ (0, p) = (A.param i p).val)
    (L : UnitAnnulusSliceUnknowns A i p₀ ≃L[ℝ] Vec d) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    let D₀ := fderiv ℝ F₀ (e₀, z₀)
    DifferentiableAt ℝ F₀ (e₀, z₀) →
    D₀.comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) →
    let V₀ := (L.symm : Vec d →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
    V₀.comp (unitAnnulusChartBaseArgsL B l d n) = unitAnnulusChartModelRootL A i p₀ n := by
  intro E X F₀ e₀ z₀ D₀ hF₀ hPartial V₀
  let W := ℝ × Vec l × Vec n
  let I := unitAnnulusChartBaseArgsL B l d n
  let J := unitAnnulusChartModelRootL A i p₀ n
  let w₀ : W := (r₀, p₀, y₀)
  let p : W → Vec l := fun w => w.2.1
  have hp : Continuous p := continuous_fst.comp continuous_snd
  have hZero : (fun w : W => F₀ (I w, J w)) =ᶠ[𝓝 w₀] (fun _ => 0) := by
    filter_upwards [hp.continuousAt.eventually_mem ((A.param i).open_source.mem_nhds hp₀)] with w hw
    have hθ := hΘ₀ w.2.1 hw
    simp only [F₀, I, J, unitAnnulusChartBaseArgsL_apply, unitAnnulusChartModelRootL_apply,
      unitAnnulusIntersectionResidual, Pi.zero_apply, hθ, add_zero, zero_add, ZeroMemClass.coe_zero,
      map_zero, sub_self]
  have hComp : HasFDerivAt (fun w : W => F₀ (I w, J w)) (D₀.comp (I.prod J)) w₀ :=
    HasFDerivAt.comp (g := F₀) (f := I.prod J) w₀ hF₀.hasFDerivAt (I.prod J).hasFDerivAt
  have hDeriv : D₀.comp (I.prod J) = 0 :=
    (hComp.congr_of_eventuallyEq hZero.symm).unique (hasFDerivAt_const (0 : Vec d) w₀)
  apply ContinuousLinearMap.ext
  intro w
  have hD : D₀ (I w, J w) = 0 :=
    congrArg (fun M : W →L[ℝ] Vec d => M w) hDeriv
  have hL : D₀ (0, J w) = L (J w) :=
    congrArg (fun M : X →L[ℝ] Vec d => M (J w)) hPartial
  have hSum : D₀ (I w, 0) + L (J w) = 0 := by
    rw [← hL, ← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hD
  change L.symm (-D₀ (I w, 0)) = J w
  rw [← eq_neg_of_add_eq_zero_right hSum, L.symm_apply_apply]

/-- Close residual derivatives give close raw root derivatives in base
directions, once the model derivative has been identified. -/
theorem exists_fderiv_tolerance_for_implicitGraph_chartBase
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (L : UnitAnnulusSliceUnknowns A i p₀ ≃L[ℝ] Vec d)
    (D₀ : UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀ →L[ℝ] Vec d) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let I := unitAnnulusChartBaseArgsL B l d n
    let J := unitAnnulusChartModelRootL A i p₀ n
    let V₀ := (L.symm : Vec d →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
    D₀.comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) →
    V₀.comp I = J →
    ∀ ζ : ℝ, 0 < ζ → ∃ κ : ℝ, 0 < κ ∧
      ∀ {F : E × X → Vec d} {g : E → X} {t : E} {DF : E × X →L[ℝ] Vec d} {V : E →L[ℝ] X},
        HasFDerivAt F DF (t, g t) → HasFDerivAt g V t →
        ((fun s => F (s, g s)) =ᶠ[𝓝 t] (fun _ => 0)) → ‖DF - D₀‖ ≤ κ →
        ‖V.comp I - J‖ ≤ ζ := by
  intro E X I J V₀ hPartial hModel ζ hζ
  obtain ⟨κ, hκ, hStable⟩ := exists_fderiv_tolerance_for_implicitGraph L D₀ hPartial hζ
  refine ⟨κ, hκ, ?_⟩
  intro F g t DF V hF hg hZero hDiff
  have hClose : ‖V - V₀‖ ≤ ζ := hStable hF hg hZero hDiff
  rw [← hModel, ← sub_comp]
  calc
    ‖(V - V₀).comp I‖ ≤ ‖V - V₀‖ * ‖I‖ := opNorm_comp_le _ _
    _ ≤ ‖V - V₀‖ := mul_le_of_le_one_right (norm_nonneg (V - V₀)) norm_unitAnnulusChartBaseArgsL_le_one
    _ ≤ ζ := hClose

end Schauder.Analyticity
