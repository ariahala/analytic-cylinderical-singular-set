import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalIntersection
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionCoordinates

/-! Local uniqueness measured in the physical angle and normal displacement. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 65000 in
/-- Near a regular model point, two physical roots agree if the horizontal
chart is sufficiently close to the model. The physical uniqueness ball moves
with the prescribed radius and angle. It is chosen small enough that the
chart inverse sends **both** roots into the same local uniqueness ball. -/
theorem exists_local_unitAnnulusPhysicalIntersectionUniqueness
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i p₀) = (A.param i p₀).val) (hT₀ : T (0, A.param i p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G) :
    ∃ (ε η : ℝ), 0 < ε ∧ 0 < η ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n),
      IsOpen O ∧ (r₀, A.param i p₀, y₀) ∈ O ∧
      ∀ x ∈ O, ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        UnitAnnulusHorizontalChartSmall A i G u ε →
        ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
        ∀ z ∈ ball (unitAnnulusPhysicalModel x) η, ∀ z' ∈ ball (unitAnnulusPhysicalModel x) η,
          z.2.2 ∈ sphericalNormalFiber Γ x.2.1 → z'.2.2 ∈ sphericalNormalFiber Γ x.2.1 →
          unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0 →
          unitAnnulusPhysicalIntersectionResidual Θ T u a b x z' = 0 → z = z' := by
  let e := A.param i
  let x₀ : UnitAnnulusPhysicalBase Γ n := (r₀, e p₀, y₀)
  let e₀ : UnitAnnulusSliceParameters B l d n := (0, (0, p₀), r₀, y₀)
  let z₀ : UnitAnnulusSliceUnknowns A i p₀ := (r₀, p₀, 0)
  obtain ⟨V, s, R, δ, _, _, hs, hR, hδ, hparam, _, hfiber, hsolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection A hsphere i p₀ hp₀ r₀ hr₀ y₀
      (unitAnnulusAngularChartField A i Θ) (unitAnnulusAngularChartField A i T)
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀
  have hpTarget : e p₀ ∈ e.target := e.map_source hp₀
  have hInvNear : e.target ∩ e.symm ⁻¹' ball p₀ R ∈ 𝓝 (e p₀) :=
    inter_mem (e.open_target.mem_nhds hpTarget)
      ((e.continuousAt_symm hpTarget).eventually_mem
        ((e.left_inv hp₀).symm ▸ ball_mem_nhds p₀ hR))
  obtain ⟨angleRadius, hangleRadius, hAngleInverse⟩ := Metric.mem_nhds_iff.mp hInvNear
  have hAngle : ∀ᶠ x in 𝓝 x₀, x.2.1 ∈ ball (e p₀) (angleRadius / 2) :=
    (continuousAt_snd.fst : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => x.2.1) x₀).eventually_mem
      (ball_mem_nhds _ (half_pos hangleRadius))
  have hRadial : ∀ᶠ x in 𝓝 x₀, x.1 ∈ ball r₀ (R / 2) :=
    (continuousAt_fst : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => x.1) x₀).eventually_mem
      (ball_mem_nhds _ (half_pos hR))
  have hModel := eventually_unitAnnulusChartModelParameters_mem_ball (B := B) A i hp₀ r₀ y₀ (half_pos hs)
  have hNear : {x : UnitAnnulusPhysicalBase Γ n | x.2.1 ∈ e.target ∧
      unitAnnulusChartModelParameters B A i x ∈ ball e₀ (s / 2) ∧
      x.2.1 ∈ ball (e p₀) (angleRadius / 2) ∧ x.1 ∈ ball r₀ (R / 2)} ∈ 𝓝 x₀ := by
    filter_upwards [hModel, hAngle, hRadial] with x hx hθ ht
    exact ⟨hx.1, hx.2, hθ, ht⟩
  obtain ⟨ρ, hρ, hO⟩ := Metric.mem_nhds_iff.mp hNear
  let ε := min δ (s / 2)
  let η := min (angleRadius / 2) (R / 2)
  refine ⟨ε, η, lt_min hδ (half_pos hs), lt_min (half_pos hangleRadius) (half_pos hR),
    ball x₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
  intro x hx u hu a b ha hb z hz z' hz' hν hν' hF hF'
  obtain ⟨hxTarget, hxParam, hxAngle, hxRadial⟩ := hO hx
  let p := e.symm x.2.1
  let eₓ : UnitAnnulusSliceParameters B l d n := (a, (b, p), x.1, x.2.2)
  have hPhysicalBase : (x.1, e p, x.2.2) = x :=
    Prod.ext rfl (Prod.ext (e.right_inv hxTarget) rfl)
  have heₓ : eₓ ∈ ball e₀ s :=
    unitAnnulusSliceParameters_mem_ball_of_model_mem_half e₀ p x.1 x.2.2 a b
      (min_le_right δ (s / 2)) ha hb hxParam
  obtain ⟨L, hL⟩ := hfiber p (hparam eₓ heₓ).1.2
  have huδ := hu.mono (min_le_left δ (s / 2))
  obtain ⟨g, _, hg⟩ := hsolve (unitAnnulusHorizontalChartField A i u) huδ.1 huδ.2.1 huδ.2.2
  have hDecode (w : UnitAnnulusPhysicalRoot Γ) (hw : w ∈ ball (unitAnnulusPhysicalModel x) η)
      (hwν : w.2.2 ∈ sphericalNormalFiber Γ x.2.1)
      (hwF : unitAnnulusPhysicalIntersectionResidual Θ T u a b x w = 0) :
      unitAnnulusDecodeIntersectionRoot A i p₀ p (g eₓ) = w := by
    have hc : dist w.1 x.1 < η ∧ dist w.2.1 x.2.1 < η ∧ ‖w.2.2‖ < η := by
      simpa only [Metric.mem_ball, unitAnnulusPhysicalModel, Prod.dist_eq, dist_zero_right, max_lt_iff] using hw
    have hω : w.2.1 ∈ ball (e p₀) angleRadius := by
      apply Metric.mem_ball.mpr
      exact ((dist_triangle w.2.1 x.2.1 (e p₀)).trans_lt
        (add_lt_add (hc.2.1.trans_le (min_le_left _ _)) (mem_ball.mp hxAngle))).trans_eq (add_halves _)
    have hTime : dist w.1 r₀ < R :=
      ((dist_triangle w.1 x.1 r₀).trans_lt
        (add_lt_add (hc.1.trans_le (min_le_right _ _)) (mem_ball.mp hxRadial))).trans_eq (add_halves _)
    have hνp : w.2.2 ∈ sphericalNormalFiber Γ (e p) := by
      rw [e.right_inv hxTarget]
      exact hwν
    let enc := unitAnnulusEncodeIntersectionRoot A i L w hνp
    have hEnc : enc ∈ ball z₀ R := by
      change dist (unitAnnulusEncodeIntersectionRoot A i L w hνp) (r₀, p₀, 0) < R
      rw [unitAnnulusEncodeIntersectionRoot_dist_model]
      exact max_lt hTime (max_lt (mem_ball.mp (hAngleInverse hω).2)
        (hc.2.2.trans_le ((min_le_right _ _).trans (half_le_self hR.le))))
    have hDec : unitAnnulusDecodeIntersectionRoot A i p₀ p enc = w :=
      unitAnnulusDecodeIntersectionRoot_encode A i L hL w (hAngleInverse hω).1 hνp
    have hEq := unitAnnulusIntersectionResidual_eq_physical A i p₀ p Θ T u a b x.1 x.2.2 enc
    change unitAnnulusIntersectionResidual A i p₀ (unitAnnulusAngularChartField A i Θ)
      (unitAnnulusAngularChartField A i T) (unitAnnulusHorizontalChartField A i u)
      (eₓ, enc) = unitAnnulusPhysicalIntersectionResidual Θ T u a b
        (x.1, e p, x.2.2) (unitAnnulusDecodeIntersectionRoot A i p₀ p enc) at hEq
    rw [hPhysicalBase, hDec, hwF] at hEq
    have huniq : enc = g eₓ := (hg eₓ heₓ).2.2 enc hEnc hEq
    exact (congrArg (unitAnnulusDecodeIntersectionRoot A i p₀ p) huniq.symm).trans hDec
  exact (hDecode z hz hν hF).symm.trans (hDecode z' hz' hν' hF')

end Schauder.Analyticity
