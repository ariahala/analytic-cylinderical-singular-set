import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalIntersection
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionCoordinates

/-! Local physical existence for the unit-annulus intersection equation. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- A fixed local chart gives one smooth branch for a small horizontal graph.
On a physical neighborhood, the branch gives roots within the prescribed
model tolerance and its decoded normal vector is smooth in the chart parameters. -/
theorem exists_local_unitAnnulusPhysicalIntersection_smooth_with_fderiv_close
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i p₀) = (A.param i p₀).val)
    (hT₀ : T (0, A.param i p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (η : ℝ) (hη : 0 < η) (κ : ℝ) (hκ : 0 < κ) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    let residual := unitAnnulusIntersectionResidual A i p₀
      (unitAnnulusAngularChartField A i Θ) (unitAnnulusAngularChartField A i T)
    ContDiffAt ℝ ∞ (residual 0) (e₀, z₀) ∧
    (fderiv ℝ (residual 0) (e₀, z₀)).comp (ContinuousLinearMap.inr ℝ E X) =
      unitAnnulusModelIntersectionL A i p₀ r₀ ∧
    ∃ ε s : ℝ, 0 < ε ∧ 0 < s ∧ ∃ V : Set (UnitAnnulusPhysicalBase Γ n), IsOpen V ∧
      (r₀, A.param i p₀, y₀) ∈ V ∧ (∀ x ∈ V, x.2.1 ∈ (A.param i).target) ∧
      ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧
          (∀ e ∈ ball e₀ s, residual (unitAnnulusHorizontalChartField A i u) (e, g e) = 0) ∧
          ∀ x ∈ V, ∀ a b, ‖a‖ < ε → ‖b‖ < ε →
            let p := (A.param i).symm x.2.1
            let e : E := (a, (b, p), x.1, x.2.2)
            let z := unitAnnulusDecodeIntersectionRoot A i p₀ p (g e)
            e ∈ ball e₀ s ∧
              ContDiffAt ℝ ∞
                (fun w : E => (unitAnnulusDecodeIntersectionRoot A i p₀ w.2.1.2 (g w)).2.2) e ∧
              z ∈ ball (unitAnnulusPhysicalModel x) η ∧
              z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
              unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0 ∧
              ContDiffAt ℝ ∞ (residual (unitAnnulusHorizontalChartField A i u)) (e, g e) ∧
              ‖fderiv ℝ (residual (unitAnnulusHorizontalChartField A i u)) (e, g e) -
                fderiv ℝ (residual 0) (e₀, z₀)‖ ≤ κ := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let x₀ : UnitAnnulusPhysicalBase Γ n := (r₀, A.param i p₀, y₀)
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨δ, hδ, hAngle⟩ :=
    exists_unitAnnulusDecodeIntersectionRoot_angle_dist_lt A i hp₀ hhalf
  let Rmax := min δ (η / 2)
  have hRmax : 0 < Rmax := lt_min hδ hhalf
  obtain ⟨hSmoothModel, hAtModel, P, s, R, ε₀, _, _, hs, _, hε₀, hRadius, hParams, _, hFiber, hSolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection_within_radius_with_fderiv_close A hsphere i p₀ hp₀ r₀ hr₀ y₀
      (unitAnnulusAngularChartField A i Θ) (unitAnnulusAngularChartField A i T)
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ Rmax hRmax κ hκ
  let ε := min ε₀ (s / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hs)
  obtain ⟨Q, hQ, hp₀Q, _, hSmoothQ, _⟩ := exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  let Good : Set (UnitAnnulusPhysicalBase Γ n) :=
    {x | ((x.2.1 ∈ (A.param i).target ∧ unitAnnulusChartModelParameters B A i x ∈ ball e₀ (s / 2)) ∧
      unitAnnulusPhysicalModel x ∈ ball (unitAnnulusPhysicalModel x₀) (η / 2)) ∧
      (A.param i).symm x.2.1 ∈ Q}
  have hChart : ∀ᶠ x in 𝓝 x₀,
      x.2.1 ∈ (A.param i).target ∧ unitAnnulusChartModelParameters B A i x ∈ ball e₀ (s / 2) :=
    eventually_unitAnnulusChartModelParameters_mem_ball (B := B) A i hp₀ r₀ y₀ (half_pos hs)
  have hPhysical : ∀ᶠ x in 𝓝 x₀,
      unitAnnulusPhysicalModel x ∈ ball (unitAnnulusPhysicalModel x₀) (η / 2) :=
    continuous_unitAnnulusPhysicalModel.continuousAt.eventually_mem (ball_mem_nhds _ hhalf)
  have hInv : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => (A.param i).symm x.2.1) x₀ :=
    ((A.param i).continuousAt_symm ((A.param i).map_source hp₀)).comp_of_eq continuousAt_snd.fst rfl
  have hQn : Q ∈ 𝓝 ((A.param i).symm (A.param i p₀)) := by
    rw [(A.param i).left_inv hp₀]
    exact hQ.mem_nhds hp₀Q
  have hGood : Good ∈ 𝓝 x₀ := (hChart.and hPhysical).and (hInv.eventually_mem hQn)
  obtain ⟨τ, hτ, hV⟩ := Metric.mem_nhds_iff.mp hGood
  refine ⟨hSmoothModel, hAtModel, ε, s, hε, hs, ball x₀ τ, isOpen_ball, mem_ball_self hτ,
    fun x hx => (hV hx).1.1.1, ?_⟩
  intro u hu
  have hu₀ := hu.mono (show ε ≤ ε₀ from min_le_left _ _)
  obtain ⟨hDiff, g, hg, hGraph⟩ := hSolve (unitAnnulusHorizontalChartField A i u)
    hu₀.1 hu₀.2.1 hu₀.2.2
  refine ⟨g, hg, fun e he => (hGraph e he).2.1, ?_⟩
  intro x hx a b ha hb
  obtain ⟨⟨⟨hTarget, hModel⟩, hNear⟩, hpQ⟩ := hV hx
  let p := (A.param i).symm x.2.1
  have hθ : A.param i p = x.2.1 := (A.param i).right_inv hTarget
  have hxEq : (x.1, A.param i p, x.2.2) = x := Prod.ext rfl (Prod.ext hθ rfl)
  let e : E := (a, (b, p), x.1, x.2.2)
  have he : e ∈ ball e₀ s :=
    unitAnnulusSliceParameters_mem_ball_of_model_mem_half e₀ p x.1 x.2.2 a b
      (min_le_right _ _) ha hb hModel
  obtain ⟨L, hL⟩ := hFiber p (hParams e he).1.2
  have hNormal : ContDiffAt ℝ ∞
      (fun w : E => (unitAnnulusDecodeIntersectionRoot A i p₀ w.2.1.2 (g w)).2.2) e := by
    have hg' := (hg e he).contDiffAt (isOpen_ball.mem_nhds he)
    have hTransport : ContDiffAt ℝ ∞ (fun w : E => unitAnnulusBaseNormalCoordinates A i p₀ w.2.1.2) e :=
      ContDiffAt.comp (g := unitAnnulusBaseNormalCoordinates A i p₀) (f := fun w : E => w.2.1.2) e
        ((hSmoothQ p hpQ).contDiffAt (hQ.mem_nhds hpQ)) contDiffAt_snd.fst.snd
    have hValue : ContDiffAt ℝ ∞ (fun w : E => (g w).2.2.val) e :=
      (sphericalNormalFiber Γ (A.param i p₀)).subtypeL.contDiff.contDiffAt.comp e hg'.snd.snd
    exact hTransport.clm_apply hValue
  let v : X := g e
  obtain ⟨hv, hZero, _⟩ := hGraph e he
  have hvmax : dist v z₀ < Rmax := mem_ball.mp (hRadius hv)
  let z := unitAnnulusDecodeIntersectionRoot A i p₀ p v
  have hAngle' : dist z.2.1 (A.param i p₀) < η / 2 :=
    hAngle r₀ p v (hvmax.trans_le (min_le_left _ _))
  have hCoord : dist v.1 r₀ < Rmax ∧ dist v.2.1 p₀ < Rmax ∧ ‖v.2.2‖ < Rmax := by
    change dist v (r₀, p₀, 0) < Rmax at hvmax
    rwa [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right] at hvmax
  have hDecoded : dist z (unitAnnulusPhysicalModel x₀) < η / 2 := by
    change dist z (r₀, A.param i p₀, 0) < η / 2
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right]
    refine ⟨hCoord.1.trans_le (min_le_right _ _), hAngle', ?_⟩
    change ‖unitAnnulusBaseNormalCoordinates A i p₀ p v.2.2.val‖ < η / 2
    rw [← hL v.2.2]
    change ‖L v.2.2‖ < η / 2
    rw [L.norm_map]
    exact hCoord.2.2.trans_le (min_le_right _ _)
  refine ⟨he, hNormal, mem_ball.mpr ?_, ?_, ?_, (hDiff (e, g e) ⟨he, hv⟩).1,
    (hDiff (e, g e) ⟨he, hv⟩).2⟩
  · have hNear' : dist (unitAnnulusPhysicalModel x₀) (unitAnnulusPhysicalModel x) < η / 2 := by
      rw [dist_comm]
      exact mem_ball.mp hNear
    calc
      dist z (unitAnnulusPhysicalModel x) ≤
          dist z (unitAnnulusPhysicalModel x₀) +
            dist (unitAnnulusPhysicalModel x₀) (unitAnnulusPhysicalModel x) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hDecoded hNear'
      _ = η := add_halves _
  · change unitAnnulusBaseNormalCoordinates A i p₀ p v.2.2.val ∈
      sphericalNormalFiber Γ x.2.1
    rw [← hθ, ← hL v.2.2]
    exact (L v.2.2).property
  · have hRes :=
      (unitAnnulusIntersectionResidual_eq_physical A i p₀ p Θ T u a b x.1 x.2.2 v).symm.trans hZero
    change unitAnnulusPhysicalIntersectionResidual Θ T u a b (x.1, A.param i p, x.2.2) z = 0 at hRes
    rw [hxEq] at hRes
    exact hRes

/-- The smooth local intersection branch with the original physical bounds. -/
theorem exists_local_unitAnnulusPhysicalIntersection_smooth
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i p₀) = (A.param i p₀).val)
    (hT₀ : T (0, A.param i p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (η : ℝ) (hη : 0 < η) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    ∃ ε s : ℝ, 0 < ε ∧ 0 < s ∧ ∃ V : Set (UnitAnnulusPhysicalBase Γ n), IsOpen V ∧
      (r₀, A.param i p₀, y₀) ∈ V ∧ (∀ x ∈ V, x.2.1 ∈ (A.param i).target) ∧
      ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧
          ∀ x ∈ V, ∀ a b, ‖a‖ < ε → ‖b‖ < ε →
            let p := (A.param i).symm x.2.1
            let e : E := (a, (b, p), x.1, x.2.2)
            let z := unitAnnulusDecodeIntersectionRoot A i p₀ p (g e)
            e ∈ ball e₀ s ∧
              ContDiffAt ℝ ∞
                (fun w : E => (unitAnnulusDecodeIntersectionRoot A i p₀ w.2.1.2 (g w)).2.2) e ∧
              z ∈ ball (unitAnnulusPhysicalModel x) η ∧
              z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
              unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0 := by
  obtain ⟨_, _, ε, s, hε, hs, V, hV, hCenter, hTarget, hBranch⟩ :=
    exists_local_unitAnnulusPhysicalIntersection_smooth_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ Θ T hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ η hη 1 one_pos
  refine ⟨ε, s, hε, hs, V, hV, hCenter, hTarget, ?_⟩
  intro u hu
  obtain ⟨g, hg, _, hFields⟩ := hBranch u hu
  refine ⟨g, hg, ?_⟩
  intro x hx a b ha hb
  obtain ⟨he, hDiff, hz, hNormal, hZero, _, _⟩ := hFields x hx a b ha hb
  exact ⟨he, hDiff, hz, hNormal, hZero⟩

/-- Each reference chart gives physical intersection points within any
prescribed model tolerance, on a physical neighborhood and with a fixed
smallness threshold for the perturbation, translation, and link label. -/
theorem exists_local_unitAnnulusPhysicalIntersection
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i p₀) = (A.param i p₀).val)
    (hT₀ : T (0, A.param i p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∃ V : Set (UnitAnnulusPhysicalBase Γ n), IsOpen V ∧
      (r₀, A.param i p₀, y₀) ∈ V ∧
      ∀ x ∈ V, ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∀ a b, ‖a‖ < ε → ‖b‖ < ε →
          ∃ z ∈ ball (unitAnnulusPhysicalModel x) η,
            z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
              unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0 := by
  obtain ⟨ε, _, hε, _, V, hV, hCenter, _, hBranch⟩ :=
    exists_local_unitAnnulusPhysicalIntersection_smooth A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ η hη
  refine ⟨ε, hε, V, hV, hCenter, ?_⟩
  intro x hx u hu a b ha hb
  obtain ⟨g, _, hg⟩ := hBranch u hu
  exact ⟨_, (hg x hx a b ha hb).2.2⟩

end Schauder.Analyticity
