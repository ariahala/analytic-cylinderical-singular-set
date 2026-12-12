import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeDerivativeStability
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelDerivativeContinuity
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelTrialResidual
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelVariation
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap

/-! The local trial normal derivative is close to its model on an annular chart. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

variable {d l n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- On a neighborhood of a reference annular point, the decoded local
intersection branch has trial normal derivative arbitrarily close to
the model, uniformly for the allowed perturbations and trial parameters. -/
theorem exists_local_unitAnnulusPhysicalIntersection_normalDerivative_close
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i p₀) = (A.param i p₀).val)
    (hT₀ : T (0, A.param i p₀) = 1)
    (hVelocity : ∀ b : B, (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p₀)) (b, 0) ∈
      sphericalNormalFiber Γ (A.param i p₀))
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    let Trial := Vec d × B
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (UnitAnnulusPhysicalBase Γ n),
      IsOpen V ∧ (r₀, A.param i p₀, y₀) ∈ V ∧ (∀ x ∈ V, x.2.1 ∈ (A.param i).target) ∧
      ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∀ x ∈ V, ∃ z : Trial → UnitAnnulusPhysicalRoot Γ,
          ∀ t ∈ ball (0 : Trial) ε,
            let p := (A.param i).symm x.2.1
            z t ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x (z t) ∧
            ‖fderiv ℝ (fun a : Trial => (z a).2.2) t -
              unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (x.1, p)‖ ≤ ζ := by
  let C := A.param i
  let Trial := Vec d × B
  let E := UnitAnnulusSliceParameters B l d n
  let N := ↥(sphericalNormalFiber Γ (C p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let x₀ : UnitAnnulusPhysicalBase Γ n := (r₀, C p₀, y₀)
  let Θc := unitAnnulusAngularChartField A i Θ
  let Tc := unitAnnulusAngularChartField A i T
  let F₀ := unitAnnulusIntersectionResidual A i p₀ Θc Tc (0 : (ℝ × Vec l × Vec n) → Vec d)
  let D₀ := fderiv ℝ F₀ (e₀, z₀)
  let J := unitAnnulusModelIntersectionL A i p₀ r₀
  have hJ := unitAnnulusModelIntersectionL_bijective A hsphere hp₀ hr₀
  let L : X ≃L[ℝ] Vec d :=
    ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hJ.1) (LinearMap.range_eq_top.mpr hJ.2)
  obtain ⟨hF₀, hD₀, _⟩ :=
    exists_local_unitAnnulusPhysicalIntersection_smooth_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ Θ T hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ η hη 1 one_pos
  let V₀ : E →L[ℝ] X := (L.symm : Vec d →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
  let read : X →L[ℝ] Vec d :=
    (sphericalNormalFiber Γ (C p₀)).subtypeL.comp ((snd ℝ (Vec l) N).comp (snd ℝ ℝ (Vec l × N)))
  let Q (p : Vec l) : X →L[ℝ] Vec d := (unitAnnulusBaseNormalCoordinates A i p₀ p).comp read
  let I := unitAnnulusTrialParameterArgsL B l d n
  let M := unitAnnulusGaugeModelTrialNormalL A i Θc
  have hΘat : ContDiffAt ℝ ∞ Θc (0, p₀) :=
    (hΘ _ ⟨h0, hp₀⟩).contDiffAt ((hU.prod C.open_source).mem_nhds ⟨h0, hp₀⟩)
  have hΘslice : HasFDerivAt (fun b : B => Θc (b, p₀))
      ((fderiv ℝ Θc (0, p₀)).comp (inl ℝ B (Vec l))) 0 :=
    HasFDerivAt.comp (g := Θc) (f := fun b : B => (b, p₀)) (0 : B)
      (hΘat.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left (0 : B) p₀)
  have hCenter : (Q p₀).comp (V₀.comp I) = M (r₀, p₀) := by
    apply ContinuousLinearMap.ext
    intro t
    let w : N := ⟨(fderiv ℝ Θc (0, p₀)) (t.2, 0), hVelocity t.2⟩
    have hTrial := fderiv_unitAnnulusModelTrialResidual_apply A i p₀ r₀ y₀ Θc Tc
      (hF₀.differentiableAt (by simp)) hΘslice.differentiableAt t.1 t.2
    rw [hΘslice.fderiv] at hTrial
    have hEq : J (V₀ (I t)) = t.1 + r₀ • w.val := by
      change L (L.symm (-D₀ ((I t), 0))) = _
      rw [L.apply_symm_apply, unitAnnulusTrialParameterArgsL_apply]
      simpa only [ContinuousLinearMap.comp_apply, inl_apply, neg_neg] using congrArg Neg.neg hTrial
    change (unitAnnulusBaseNormalCoordinates A i p₀ p₀) ((V₀ (I t)).2.2.val) = M (r₀, p₀) t
    rw [unitAnnulusBaseNormalCoordinates_self, one_apply_eq_self,
      unitAnnulusGaugeModelTrialNormalL_apply]
    exact unitAnnulusModelNormalVariation_eq A hp₀ r₀ (V₀ (I t)) t.1 w hEq
  obtain ⟨P, hP, hpP, _, hQdiff, hQisom⟩ :=
    exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  have hQ : ContinuousAt Q p₀ :=
    ((hQdiff _ hpP).contDiffAt (hP.mem_nhds hpP)).continuousAt.clm_comp continuousAt_const
  have hQNorm (p : Vec l) (hp : p ∈ P) : ‖Q p‖ ≤ 1 := by
    obtain ⟨T, hT⟩ := hQisom p hp
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖unitAnnulusBaseNormalCoordinates A i p₀ p w.2.2.val‖ ≤ 1 * ‖w‖
    rw [← hT w.2.2, one_mul]
    change ‖T w.2.2‖ ≤ ‖w‖
    rw [T.norm_map]
    exact (_root_.norm_snd_le w.2).trans (_root_.norm_snd_le w)
  let compared (w : ℝ × Vec l) := (Q w.2).comp (V₀.comp I) - M w
  have hCompared : ContinuousAt compared (r₀, p₀) :=
    ((hQ.comp_of_eq continuousAt_snd rfl).clm_comp continuousAt_const).sub
      (continuousAt_unitAnnulusGaugeModelTrialNormalL A hsphere i Θc hU h0 hΘ r₀ hp₀)
  have hCompared₀ : compared (r₀, p₀) = 0 := by
    change (Q p₀).comp (V₀.comp I) - M (r₀, p₀) = 0
    rw [hCenter, sub_self]
  have hComparedBall : compared (r₀, p₀) ∈ ball 0 (ζ / 2) := by
    rw [hCompared₀]
    exact mem_ball_self (half_pos hζ)
  have hComNear : ∀ᶠ w in 𝓝 (r₀, p₀), ‖(Q w.2).comp (V₀.comp I) - M w‖ < ζ / 2 :=
    (hCompared.eventually_mem (isOpen_ball.mem_nhds hComparedBall)).mono
      fun _ hw => mem_ball_zero_iff.mp hw
  have hChart : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => C.symm x.2.1) x₀ :=
    (C.continuousAt_symm (C.map_source hp₀)).comp_of_eq continuousAt_snd.fst rfl
  have hChart₀ : C.symm x₀.2.1 = p₀ := C.left_inv hp₀
  have hChartT : Tendsto (fun x : UnitAnnulusPhysicalBase Γ n => C.symm x.2.1) (𝓝 x₀) (𝓝 p₀) := by
    simpa only [hChart₀] using hChart.tendsto
  have hCoordsT : Tendsto (fun x : UnitAnnulusPhysicalBase Γ n => (x.1, C.symm x.2.1))
      (𝓝 x₀) (𝓝 (r₀, p₀)) := by
    have hCoords₀ : (x₀.1, C.symm x₀.2.1) = (r₀, p₀) := Prod.ext rfl hChart₀
    simpa only [hCoords₀] using (continuousAt_fst.prodMk hChart).tendsto
  have hQnearX : ∀ᶠ x in 𝓝 x₀, C.symm x.2.1 ∈ P :=
    hChartT.eventually (hP.mem_nhds hpP)
  have hComNearX : ∀ᶠ x in 𝓝 x₀, ‖(Q (C.symm x.2.1)).comp (V₀.comp I) -
      M (x.1, C.symm x.2.1)‖ < ζ / 2 :=
    hCoordsT.eventually hComNear
  obtain ⟨κ, hκ, hGStable⟩ := exists_fderiv_tolerance_for_implicitGraph L D₀ hD₀
    (half_pos hζ)
  obtain ⟨_, _, ε, s, hε, _, W, hW, hx₀, hTarget, hBranch⟩ :=
    exists_local_unitAnnulusPhysicalIntersection_smooth_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ Θ T hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ η hη κ hκ
  have hWnear : ∀ᶠ x in 𝓝 x₀, x ∈ W := hW.mem_nhds hx₀
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp
    (hWnear.and (hQnearX.and hComNearX))
  refine ⟨ε, hε, ball x₀ r, isOpen_ball, mem_ball_self hr, fun x hx => hTarget x (hR hx).1, ?_⟩
  intro u hu x hx
  obtain ⟨g, hg, hGraphZero, hGraph⟩ := hBranch u hu
  let p := C.symm x.2.1
  let ins (t : Trial) : E := (t.1, (t.2, p), x.1, x.2.2)
  let z (t : Trial) := unitAnnulusDecodeIntersectionRoot A i p₀ p (g (ins t))
  refine ⟨z, ?_⟩
  intro t ht
  have ht' : ‖t.1‖ < ε ∧ ‖t.2‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using ht
  obtain ⟨he, _, hz, hn, hZero, hF, hErr⟩ := hGraph x (hR hx).1 t.1 t.2 ht'.1 ht'.2
  let F := unitAnnulusIntersectionResidual A i p₀ Θc Tc (unitAnnulusHorizontalChartField A i u)
  let e := ins t
  change e ∈ ball e₀ s at he
  change z t ∈ ball (unitAnnulusPhysicalModel x) η at hz
  change (z t).2.2 ∈ sphericalNormalFiber Γ x.2.1 at hn
  change unitAnnulusPhysicalIntersectionResidual Θ T u t.1 t.2 x (z t) = 0 at hZero
  change ContDiffAt ℝ ∞ F (e, g e) at hF
  change ‖fderiv ℝ F (e, g e) - D₀‖ ≤ κ at hErr
  have hRoot : UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x (z t) := ⟨hn, hZero⟩
  refine ⟨hz, hRoot, ?_⟩
  have hgAt := (hg e he).contDiffAt (isOpen_ball.mem_nhds he)
  have hEqZero : (fun a : E => F (a, g a)) =ᶠ[𝓝 e] (fun _ => 0) := by
    filter_upwards [isOpen_ball.mem_nhds he] with a ha
    exact hGraphZero a ha
  have hStability : ‖fderiv ℝ g e - V₀‖ ≤ ζ / 2 :=
    hGStable (F := F) (g := g) (t := e) (hF.differentiableAt (by simp)).hasFDerivAt
      (hgAt.differentiableAt (by simp)).hasFDerivAt hEqZero hErr
  have hins : HasFDerivAt ins I t := hasFDerivAt_unitAnnulusTrialParameterInsert p x.1 x.2.2 t
  have hNormal : HasFDerivAt (fun a : Trial => (z a).2.2)
      ((Q p).comp ((fderiv ℝ g e).comp I)) t :=
    (Q p).hasFDerivAt.comp t ((hgAt.differentiableAt (by simp)).hasFDerivAt.comp t hins)
  rw [hNormal.fderiv]
  have hPart : ‖(Q p).comp ((fderiv ℝ g e).comp I) - (Q p).comp (V₀.comp I)‖ ≤ ζ / 2 := by
    rw [← (Q p).comp_sub, ← sub_comp]
    have hI : ‖(fderiv ℝ g e - V₀).comp I‖ ≤ ζ / 2 := calc
      _ ≤ ‖fderiv ℝ g e - V₀‖ * ‖I‖ := opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g e - V₀‖ :=
        mul_le_of_le_one_right (norm_nonneg (fderiv ℝ g e - V₀)) norm_unitAnnulusTrialParameterArgsL_le_one
      _ ≤ ζ / 2 := hStability
    calc
      _ ≤ ‖Q p‖ * ‖(fderiv ℝ g e - V₀).comp I‖ := opNorm_comp_le _ _
      _ ≤ 1 * (ζ / 2) := mul_le_mul (hQNorm p (hR hx).2.1) hI
        (norm_nonneg ((fderiv ℝ g e - V₀).comp I)) zero_le_one
      _ = ζ / 2 := one_mul _
  calc
    _ = ‖((Q p).comp ((fderiv ℝ g e).comp I) - (Q p).comp (V₀.comp I)) +
          ((Q p).comp (V₀.comp I) - M (x.1, p))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ζ / 2 + ζ / 2 := (norm_add_le _ _).trans (add_le_add hPart (hR hx).2.2.le)
    _ = ζ := add_halves _

end Schauder.Analyticity
