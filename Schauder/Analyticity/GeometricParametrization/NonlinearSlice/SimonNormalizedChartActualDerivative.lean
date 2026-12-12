import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceNormalizedChartInverse
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceNormalizedChartModel

/-! # Derivative bounds for the solved horizontal chart after gauge substitution -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Inserting the trial velocities while holding radius, angle, and spine fixed. -/
private noncomputable def chartTrialArgsL (B : Type*) (l d n : ℕ)
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (Vec d × B) →L[ℝ] UnitAnnulusSliceParameters B l d n :=
  (fst ℝ (Vec d) B).prod
    (((snd ℝ (Vec d) B).prod (0 : (Vec d × B) →L[ℝ] Vec l)).prod
      (0 : (Vec d × B) →L[ℝ] ℝ × Vec n))

private theorem chartTrialArgsL_apply (t : Vec d × B) :
    chartTrialArgsL B l d n t = (t.1, (t.2, 0), 0, 0) :=
  rfl

private theorem norm_chartTrialArgsL_le_one : ‖chartTrialArgsL B l d n‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro t
  rw [chartTrialArgsL_apply]
  simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg t.2), max_self, one_mul]
  exact le_rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Keeping the spine coordinate fixed and forgetting the normal component
does not enlarge the error in the actual chart derivative. -/
theorem norm_fderiv_unitAnnulusNormalizedChartMap_sub_id_le
    (i : Fin A.count) (p₀ : Vec l) {z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀}
    {x : ℝ × Vec l × Vec n} {D : (ℝ × Vec l × Vec n) →L[ℝ] UnitAnnulusSliceUnknowns A i p₀}
    (hz : HasFDerivAt z D x) :
    ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀ z) x -
      ContinuousLinearMap.id ℝ (ℝ × Vec l × Vec n)‖ ≤
      ‖D - unitAnnulusChartModelRootL A i p₀ n‖ := by
  let W := ℝ × Vec l × Vec n
  let spine : W →L[ℝ] Vec n := (snd ℝ (Vec l) (Vec n)).comp (snd ℝ ℝ (Vec l × Vec n))
  have hQ := hz.fst.prodMk (hz.snd.fst.prodMk (spine.hasFDerivAt (x := x)))
  change HasFDerivAt (unitAnnulusNormalizedChartMap i p₀ z) _ x at hQ
  rw [hQ.fderiv]
  apply opNorm_le_bound _ (norm_nonneg (D - unitAnnulusChartModelRootL A i p₀ n))
  intro w
  have hDiff := (D - unitAnnulusChartModelRootL A i p₀ n).le_opNorm w
  apply le_trans _ hDiff
  change ‖((D w).1, (D w).2.1, w.2.2) - w‖ ≤ ‖(D - unitAnnulusChartModelRootL A i p₀ n) w‖
  rw [sub_apply, unitAnnulusChartModelRootL_apply]
  change ‖((D w).1 - w.1, (D w).2.1 - w.2.1, w.2.2 - w.2.2)‖ ≤
    ‖((D w).1 - w.1, (D w).2.1 - w.2.1, (D w).2.2 - 0)‖
  change max ‖(D w).1 - w.1‖ (max ‖(D w).2.1 - w.2.1‖ ‖w.2.2 - w.2.2‖) ≤
    max ‖(D w).1 - w.1‖ (max ‖(D w).2.1 - w.2.1‖ ‖(D w).2.2 - 0‖)
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg ((D w).2.1 - w.2.1))]
  exact max_le_max le_rfl (le_max_left _ _)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The horizontal chart derivative is controlled by the raw intersection
derivative on fixed-trial directions and the derivative of the inserted gauge. -/
theorem norm_fderiv_unitAnnulusNormalizedChartMap_gauge_sub_id_le
    (i : Fin A.count) (p₀ : Vec l)
    {z : UnitAnnulusSliceParameters B l d n → UnitAnnulusSliceUnknowns A i p₀}
    {g : (ℝ × Vec l × Vec n) → Vec d × B} {x : ℝ × Vec l × Vec n}
    {Dz : UnitAnnulusSliceParameters B l d n →L[ℝ] UnitAnnulusSliceUnknowns A i p₀}
    {Dg : (ℝ × Vec l × Vec n) →L[ℝ] Vec d × B}
    (hz : HasFDerivAt z Dz ((g x).1, ((g x).2, x.2.1), x.1, x.2.2))
    (hg : HasFDerivAt g Dg x) :
    ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀
        (fun w => z ((g w).1, ((g w).2, w.2.1), w.1, w.2.2))) x -
      ContinuousLinearMap.id ℝ (ℝ × Vec l × Vec n)‖ ≤
      ‖Dz.comp (unitAnnulusChartBaseArgsL B l d n) - unitAnnulusChartModelRootL A i p₀ n‖ +
        ‖Dz‖ * ‖Dg‖ := by
  let W := ℝ × Vec l × Vec n
  let I := unitAnnulusChartBaseArgsL B l d n
  let T := chartTrialArgsL B l d n
  let J := unitAnnulusChartModelRootL A i p₀ n
  let args : W → UnitAnnulusSliceParameters B l d n := fun w => ((g w).1, ((g w).2, w.2.1), w.1, w.2.2)
  have heq : args = fun w => I w + T (g w) := by
    funext w
    simp only [args, I, T, unitAnnulusChartBaseArgsL_apply, chartTrialArgsL_apply,
      Prod.mk_add_mk, zero_add, add_zero]
  have hArgs : HasFDerivAt args (I + T.comp Dg) x := by
    rw [heq]
    exact I.hasFDerivAt.add (T.hasFDerivAt.comp x hg)
  have hCompose : HasFDerivAt (fun w => z (args w)) (Dz.comp (I + T.comp Dg)) x :=
    hz.comp x hArgs
  refine (norm_fderiv_unitAnnulusNormalizedChartMap_sub_id_le i p₀ hCompose).trans ?_
  change ‖Dz.comp (I + T.comp Dg) - J‖ ≤ ‖Dz.comp I - J‖ + ‖Dz‖ * ‖Dg‖
  rw [comp_add, add_sub_right_comm]
  refine (norm_add_le (Dz.comp I - J) (Dz.comp (T.comp Dg))).trans ?_
  refine add_le_add le_rfl ?_
  refine (opNorm_comp_le Dz (T.comp Dg)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Dz))
  exact (opNorm_comp_le T Dg).trans (mul_le_of_le_one_left (norm_nonneg Dg) norm_chartTrialArgsL_le_one)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Choose the tolerances for a nearby residual and for the gauge slope before
the perturbation and its solved chart are specified. -/
theorem exists_fderiv_tolerance_for_unitAnnulusChartGaugeSubstitution
    (i : Fin A.count) (p₀ : Vec l)
    (L : UnitAnnulusSliceUnknowns A i p₀ ≃L[ℝ] Vec d)
    (D₀ : UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀ →L[ℝ] Vec d)
    {ζ : ℝ} (hζ : 0 < ζ) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    let V₀ := (L.symm : Vec d →L[ℝ] X).comp (-(D₀.comp (inl ℝ E X)))
    D₀.comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) →
    V₀.comp (unitAnnulusChartBaseArgsL B l d n) = unitAnnulusChartModelRootL A i p₀ n →
    ∃ κ β : ℝ, 0 < κ ∧ 0 < β ∧
      ∀ {F : E × X → Vec d} {z : E → X} {g : W → Vec d × B} {x : W}
        {DF : E × X →L[ℝ] Vec d} {Dz : E →L[ℝ] X} {Dg : W →L[ℝ] Vec d × B},
        let t : E := ((g x).1, ((g x).2, x.2.1), x.1, x.2.2)
        HasFDerivAt F DF (t, z t) → HasFDerivAt z Dz t →
        ((fun s => F (s, z s)) =ᶠ[𝓝 t] (fun _ => 0)) → ‖DF - D₀‖ ≤ κ →
        HasFDerivAt g Dg x → ‖Dg‖ ≤ β →
        ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀
            (fun w => z ((g w).1, ((g w).2, w.2.1), w.1, w.2.2))) x -
          ContinuousLinearMap.id ℝ W‖ ≤ ζ := by
  intro E X W V₀ hPartial hModel
  obtain ⟨κ, hκ, hStable⟩ :=
    exists_fderiv_tolerance_for_implicitGraph L D₀ hPartial (half_pos hζ)
  let M := ‖V₀‖ + ζ / 2 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (add_nonneg (norm_nonneg V₀) (half_pos hζ).le) one_pos
  refine ⟨κ, ζ / 2 / M, hκ, div_pos (half_pos hζ) hM, ?_⟩
  intro F z g x DF Dz Dg t hF hz hZero hDF hg hDg
  have hClose : ‖Dz - V₀‖ ≤ ζ / 2 := hStable hF hz hZero hDF
  have hDz : ‖Dz‖ ≤ M := by
    calc
      ‖Dz‖ = ‖Dz - V₀ + V₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖Dz - V₀‖ + ‖V₀‖ := norm_add_le (Dz - V₀) V₀
      _ ≤ M := by dsimp only [M]; linarith only [hClose]
  have hBase : ‖Dz.comp (unitAnnulusChartBaseArgsL B l d n) -
      unitAnnulusChartModelRootL A i p₀ n‖ ≤ ζ / 2 := by
    rw [← hModel, ← sub_comp]
    exact (opNorm_comp_le (Dz - V₀) (unitAnnulusChartBaseArgsL B l d n)).trans
      ((mul_le_of_le_one_right (norm_nonneg (Dz - V₀)) norm_unitAnnulusChartBaseArgsL_le_one).trans hClose)
  have hGauge : ‖Dz‖ * ‖Dg‖ ≤ ζ / 2 := by
    calc
      _ ≤ M * (ζ / 2 / M) := mul_le_mul hDz hDg (norm_nonneg _) hM.le
      _ = ζ / 2 := mul_div_cancel₀ _ hM.ne'
  exact (norm_fderiv_unitAnnulusNormalizedChartMap_gauge_sub_id_le i p₀ hz hg).trans
    ((add_le_add hBase hGauge).trans_eq (add_halves _))

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A small horizontal graph admits a smooth local branch whose normalized
horizontal coordinates have derivative close to the identity after any small,
slowly varying gauge is substituted. The chart ball, graph threshold, and
gauge slope tolerance precede both the horizontal graph and the gauge.
A second solve at the same model center bounds the center displacement on
the smaller scale required for the quantitative inverse. -/
theorem exists_local_unitAnnulusNormalizedChart_gauge_fderiv_close [CompleteSpace B]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    {η ζ Rmax : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hRmax : 0 < Rmax) :
    let W := ℝ × Vec l × Vec n
    let x₀ : W := (r₀, p₀, y₀)
    ∃ R ε β : ℝ, 0 < R ∧ R ≤ Rmax ∧ 0 < ε ∧ 0 < β ∧
      ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∀ g : W → Vec d × B, ContDiffOn ℝ ∞ g (ball x₀ R) →
          (∀ x ∈ ball x₀ R, ‖g x‖ < ε) →
          (∀ x ∈ ball x₀ R, ‖fderiv ℝ g x‖ ≤ β) →
          ∃ z : W → UnitAnnulusSliceUnknowns A i p₀, ContDiffOn ℝ ∞ z (ball x₀ R) ∧
            dist (unitAnnulusNormalizedChartMap i p₀ z x₀) x₀ ≤ R / 8 ∧
            ∀ x ∈ ball x₀ R,
              let b : UnitAnnulusPhysicalBase Γ n := (x.1, A.param i x.2.1, x.2.2)
              let w := unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)
              w ∈ ball (unitAnnulusPhysicalModel b) η ∧
              UnitAnnulusPhysicalIsRoot Θ T u (g x).1 (g x).2 b w ∧
              ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀ z) x -
                ContinuousLinearMap.id ℝ W‖ ≤ ζ := by
  intro W x₀
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let θ := unitAnnulusAngularChartField A i Θ
  let transport := unitAnnulusAngularChartField A i T
  let residual : (W → Vec d) → E × X → Vec d :=
    unitAnnulusIntersectionResidual A i p₀ θ transport
  let F₀ := residual 0
  let b₀ : UnitAnnulusPhysicalBase Γ n := (r₀, A.param i p₀, y₀)
  let physical : W → UnitAnnulusPhysicalBase Γ n := fun x => (x.1, A.param i x.2.1, x.2.2)
  have hθ₀ (p : Vec l) : θ (0, p) = (A.param i p).val := (hModel _).1
  have htransport₀ : transport (0, p₀) = 1 := (hModel _).2
  obtain ⟨δ, hδ, hAngle⟩ :=
    exists_unitAnnulusDecodeIntersectionRoot_angle_dist_lt A i hp₀ (half_pos hη)
  let cap := min δ (η / 2)
  have hcap : 0 < cap := lt_min hδ (half_pos hη)
  obtain ⟨_, S, L, _, _, hS, hSZ, _, _, hSmooth, _, hPartial⟩ :=
    exists_unitAnnulusIntersectionModelNeighborhood A hsphere i p₀ hp₀ r₀ hr₀ y₀ θ transport
      hU h0 hΘ hT (hθ₀ p₀) htransport₀ hG hG₀ cap hcap
  have hDiffModel : DifferentiableAt ℝ F₀ (e₀, z₀) :=
    ((hSmooth (e₀, z₀) hSZ).contDiffAt (hS.mem_nhds hSZ)).differentiableAt (by simp)
  have hDModel := unitAnnulusModelImplicitDerivative_comp_chartBaseArgsL A i p₀ hp₀
    r₀ y₀ θ transport (fun p _ => hθ₀ p) L hDiffModel hPartial
  obtain ⟨κ, β, hκ, hβ, hStable⟩ :=
    exists_fderiv_tolerance_for_unitAnnulusChartGaugeSubstitution i p₀ L
      (fderiv ℝ F₀ (e₀, z₀)) hζ hPartial hDModel
  obtain ⟨_, _, _, s, Rz, ε₁, _, _, hs, hRz, hε₁, hInCap, hParams, _, hFiber, hSolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection_within_radius_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ θ transport hU h0 hΘ hT (hθ₀ p₀) htransport₀ hG hG₀ cap hcap κ hκ
  have hChart : ContinuousAt (fun x : W => A.param i x.2.1) x₀ :=
    ((A.param i).continuousAt hp₀).comp continuousAt_snd.fst
  have hPhysical : ContinuousAt physical x₀ :=
    continuousAt_fst.prodMk (hChart.prodMk continuousAt_snd.snd)
  have hPhysNear : ContinuousAt (fun x => unitAnnulusPhysicalModel (physical x)) x₀ :=
    continuous_unitAnnulusPhysicalModel.continuousAt.comp hPhysical
  have hBaseNear : ∀ᶠ x in 𝓝 x₀, x ∈ ball x₀ (s / 2) := ball_mem_nhds x₀ (half_pos hs)
  have hNear : ∀ᶠ x in 𝓝 x₀, x ∈ ball x₀ (s / 2) ∧
      unitAnnulusPhysicalModel (physical x) ∈ ball (unitAnnulusPhysicalModel b₀) (η / 2) :=
    hBaseNear.and (hPhysNear.eventually_mem (ball_mem_nhds (unitAnnulusPhysicalModel b₀) (half_pos hη)))
  obtain ⟨s₀, hs₀, hS₀⟩ := Metric.mem_nhds_iff.mp hNear
  let R := min s₀ Rmax
  have hR : 0 < R := lt_min hs₀ hRmax
  have hRV {x : W} (hx : x ∈ ball x₀ R) : x ∈ ball x₀ (s / 2) ∧
      unitAnnulusPhysicalModel (physical x) ∈ ball (unitAnnulusPhysicalModel b₀) (η / 2) :=
    hS₀ ((ball_subset_ball (min_le_left _ _)) hx)
  let cap₂ := min Rz (R / 8)
  have hcap₂ : 0 < cap₂ := lt_min hRz (div_pos hR (by norm_num))
  obtain ⟨_, _, _, s₂, R₂, ε₂, _, _, hs₂, _, hε₂, hInCap₂, _, _, _, hSolve₂⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection_within_radius_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ θ transport hU h0 hΘ hT (hθ₀ p₀) htransport₀ hG hG₀ cap₂ hcap₂ κ hκ
  let ε := min (min ε₁ ε₂) (min (s / 2) (s₂ / 2))
  have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂' : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεs : ε ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεs₂ : ε ≤ s₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, ε, β, hR, min_le_right _ _,
    lt_min (lt_min hε₁ hε₂) (lt_min (half_pos hs) (half_pos hs₂)), hβ, ?_⟩
  intro u hu g hg hGauge hSlope
  let F := residual (unitAnnulusHorizontalChartField A i u)
  let args : W → E := fun x => ((g x).1, ((g x).2, x.2.1), x.1, x.2.2)
  have hsmall₁ := hu.mono hε₁'
  have hsmall₂ := hu.mono hε₂'
  obtain ⟨hDeriv, raw, hRaw, hRoot⟩ :=
    hSolve (unitAnnulusHorizontalChartField A i u) hsmall₁.1 hsmall₁.2.1 hsmall₁.2.2
  obtain ⟨_, raw₂, _, hRoot₂⟩ :=
    hSolve₂ (unitAnnulusHorizontalChartField A i u) hsmall₂.1 hsmall₂.2.1 hsmall₂.2.2
  have hA (x : W) (hx : x ∈ ball x₀ R) : ‖(g x).1‖ < ε :=
    (le_max_left _ _).trans_lt (hGauge x hx)
  have hB (x : W) (hx : x ∈ ball x₀ R) : ‖(g x).2‖ < ε :=
    (le_max_right _ _).trans_lt (hGauge x hx)
  have hArgsBall (x : W) (hx : x ∈ ball x₀ R) : args x ∈ ball e₀ s := by
    apply unitAnnulusSliceParameters_mem_ball_of_model_mem_half e₀ _ _ _ _ _ hεs (hA x hx) (hB x hx)
    let I := unitAnnulusChartBaseArgsL B l d n
    apply mem_ball.mpr
    change dist (I x) (I x₀) < s / 2
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖I (x - x₀)‖ ≤ ‖I‖ * ‖x - x₀‖ := I.le_opNorm _
      _ ≤ ‖x - x₀‖ := mul_le_of_le_one_left (norm_nonneg (x - x₀)) norm_unitAnnulusChartBaseArgsL_le_one
      _ < s / 2 := by rw [← dist_eq_norm]; exact mem_ball.mp (hRV hx).1
  have hxSelf : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hArgs₂ : args x₀ ∈ ball e₀ s₂ :=
    unitAnnulusSliceParameters_mem_ball_of_model_mem_half e₀ p₀ r₀ y₀ _ _ hεs₂
      (hA x₀ hxSelf) (hB x₀ hxSelf) (mem_ball_self (half_pos hs₂))
  obtain ⟨hraw₂, hzero₂, _⟩ := hRoot₂ (args x₀) hArgs₂
  have hrawCap₂ : raw₂ (args x₀) ∈ ball z₀ cap₂ := hInCap₂ hraw₂
  have heq : raw₂ (args x₀) = raw (args x₀) :=
    (hRoot (args x₀) (hArgsBall x₀ hxSelf)).2.2 _
      (ball_subset_ball (min_le_left _ _) hrawCap₂) hzero₂
  have hCenter : dist (raw (args x₀)) z₀ ≤ R / 8 := by
    rw [← heq]
    exact (mem_ball.mp hrawCap₂).le.trans (min_le_right _ _)
  have hRootAt (x : W) (hx : x ∈ ball x₀ R) :
      let w := unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (raw (args x))
      w ∈ ball (unitAnnulusPhysicalModel (physical x)) η ∧
      UnitAnnulusPhysicalIsRoot Θ T u (g x).1 (g x).2 (physical x) w ∧
      ContDiffAt ℝ ∞ F (args x, raw (args x)) ∧
      ‖fderiv ℝ F (args x, raw (args x)) - fderiv ℝ F₀ (e₀, z₀)‖ ≤ κ := by
    have he := hArgsBall x hx
    obtain ⟨hz, hZero, _⟩ := hRoot (args x) he
    obtain ⟨N, hN⟩ := hFiber x.2.1 (hParams (args x) he).1.2
    let v := raw (args x)
    let w := unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 v
    have hv : dist v (r₀, p₀, 0) < cap := mem_ball.mp (hInCap hz)
    have hAngle' := hAngle r₀ x.2.1 v (hv.trans_le (min_le_left _ _))
    have hParts : dist v.1 r₀ < cap ∧ dist v.2.1 p₀ < cap ∧ ‖v.2.2‖ < cap := by
      rwa [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right] at hv
    have hw : dist w (unitAnnulusPhysicalModel b₀) < η / 2 := by
      change dist w (r₀, A.param i p₀, 0) < η / 2
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right]
      refine ⟨hParts.1.trans_le (min_le_right _ _), hAngle', ?_⟩
      change ‖unitAnnulusBaseNormalCoordinates A i p₀ x.2.1 v.2.2.val‖ < η / 2
      rw [← hN v.2.2]
      change ‖N v.2.2‖ < η / 2
      rw [N.norm_map]
      exact hParts.2.2.trans_le (min_le_right _ _)
    have hwNear : w ∈ ball (unitAnnulusPhysicalModel (physical x)) η := by
      apply mem_ball.mpr
      have hb := mem_ball.mp (hRV hx).2
      have hb' : dist (unitAnnulusPhysicalModel b₀) (unitAnnulusPhysicalModel (physical x)) < η / 2 := by
        rw [dist_comm]
        exact hb
      calc
        _ ≤ dist w (unitAnnulusPhysicalModel b₀) +
            dist (unitAnnulusPhysicalModel b₀) (unitAnnulusPhysicalModel (physical x)) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add hw hb'
        _ = η := add_halves _
    exact ⟨hwNear, unitAnnulusPhysicalIsRoot_decode A i N hN Θ T u (g x).1 (g x).2 x.1 x.2.2
      v hZero, (hDeriv (args x, v) ⟨he,hz⟩).1, (hDeriv (args x, v) ⟨he,hz⟩).2⟩
  have hArgs : ContDiffOn ℝ ∞ args (ball x₀ R) :=
    hg.fst.prodMk ((hg.snd.prodMk contDiff_snd.fst.contDiffOn).prodMk
      (contDiff_fst.contDiffOn.prodMk contDiff_snd.snd.contDiffOn))
  let z : W → X := fun x => raw (args x)
  refine ⟨z, hRaw.comp hArgs hArgsBall,
    (dist_unitAnnulusNormalizedChartMap_le_dist_raw i p₀ z x₀).trans hCenter, ?_⟩
  intro x hx
  have hxArgs := hArgsBall x hx
  obtain ⟨hNear, hPhysicalRoot, hDiff, hClose⟩ := hRootAt x hx
  have hraw := (hRaw (args x) hxArgs).contDiffAt (isOpen_ball.mem_nhds hxArgs)
  have hgx := (hg x hx).contDiffAt (isOpen_ball.mem_nhds hx)
  have hZero' : (fun s => F (s, raw s)) =ᶠ[𝓝 (args x)] (fun _ => 0) := by
    filter_upwards [isOpen_ball.mem_nhds hxArgs] with s hs
    exact (hRoot s hs).2.1
  exact ⟨hNear, hPhysicalRoot, hStable
    (hDiff.differentiableAt (by simp)).hasFDerivAt
    (hraw.differentiableAt (by simp)).hasFDerivAt hZero' hClose
    (hgx.differentiableAt (by simp)).hasFDerivAt (hSlope x hx)⟩

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On a compact chart core, a single graph and gauge tolerance works for
all target coordinates. The inverse balls have their larger solution balls
inside the specified open neighborhood of the core. -/
theorem exists_uniform_unitAnnulusNormalizedChart_gauge_fderiv_close [CompleteSpace B]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    {G V K : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hV : IsOpen V) (hK : IsCompact K)
    (hKG : K ⊆ G) (hKV : K ⊆ V)
    (hChart : ∀ x ∈ K, 0 < x.1 ∧ x.2.1 ∈ (A.param i).source)
    {η ζ Rmax : ℝ} (hη : 0 < η) (hζ : 0 < ζ) (hRmax : 0 < Rmax) :
    let W := ℝ × Vec l × Vec n
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ c ∈ K, ∃ R : ℝ, 0 < R ∧ R ≤ Rmax ∧
      ball c R ⊆ V ∧ x ∈ ball c (R / 8) ∧
      ∀ u, UnitAnnulusHorizontalChartSmall A i G u ε →
        ∀ g : W → Vec d × B, ContDiffOn ℝ ∞ g (ball c R) →
          (∀ w ∈ ball c R, ‖g w‖ < ε) →
          (∀ w ∈ ball c R, ‖fderiv ℝ g w‖ ≤ ε) →
          ∃ z : W → UnitAnnulusSliceUnknowns A i c.2.1, ContDiffOn ℝ ∞ z (ball c R) ∧
            dist (unitAnnulusNormalizedChartMap i c.2.1 z c) c ≤ R / 8 ∧
            ∀ w ∈ ball c R,
              let b : UnitAnnulusPhysicalBase Γ n := (w.1, A.param i w.2.1, w.2.2)
              let root := unitAnnulusDecodeIntersectionRoot A i c.2.1 w.2.1 (z w)
              root ∈ ball (unitAnnulusPhysicalModel b) η ∧
              UnitAnnulusPhysicalIsRoot Θ T u (g w).1 (g w).2 b root ∧
              ‖fderiv ℝ (unitAnnulusNormalizedChartMap i c.2.1 z) w -
                ContinuousLinearMap.id ℝ W‖ ≤ ζ := by
  classical
  intro W
  have hRoom (c : K) : ∃ ρ : ℝ, 0 < ρ ∧ ball c.val ρ ⊆ V :=
    Metric.mem_nhds_iff.mp (hV.mem_nhds (hKV c.property))
  choose ρ hρ hρV using hRoom
  have hLocal (c : K) := exists_local_unitAnnulusNormalizedChart_gauge_fderiv_close A hsphere i
    c.val.2.1 (hChart c c.property).2 c.val.1 (hChart c c.property).1 c.val.2.2
    Θ T hU h0 hΘ hT hModel hG (hKG c.property) hη hζ (lt_min hRmax (hρ c))
  choose R ε β hR hCap hε hβ hBranch using hLocal
  obtain ⟨ε₀, hε₀, P, hCover, hBound⟩ := exists_indexed_finset_subcover_with_le
    (fun _ : Unit => K) (fun _ => hK) (fun _ c => ball c.val (R c / 8))
    (fun _ _ => isOpen_ball) (fun _ c => mem_ball_self (div_pos (hR c) (by norm_num)))
    (fun _ c => min (ε c) (β c)) (fun _ c => lt_min (hε c) (hβ c))
  refine ⟨ε₀, hε₀, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hCover () hx)
  obtain ⟨hcP, hxc⟩ := mem_iUnion.mp hc
  have hSmall := hBound () c hcP
  refine ⟨c.val, c.property, R c, hR c, (hCap c).trans (min_le_left _ _),
    (ball_subset_ball ((hCap c).trans (min_le_right _ _))).trans (hρV c), hxc, ?_⟩
  intro u hu g hg0 hg1 hg2
  exact hBranch c u (hu.mono (hSmall.trans (min_le_left _ _))) g hg0
    (fun w hw => (hg1 w hw).trans_le (hSmall.trans (min_le_left _ _)))
    (fun w hw => (hg2 w hw).trans (hSmall.trans (min_le_right _ _)))

end Schauder.Analyticity
