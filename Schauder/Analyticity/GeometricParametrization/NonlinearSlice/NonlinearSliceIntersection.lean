import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionIFT
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionModel
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceNormalCoordinates

/-! # The unit-annulus intersection equation for the nonlinear slice -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff NNReal Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Translation, link label and reference angle, radius, and spine point. -/
abbrev UnitAnnulusSliceParameters (B : Type*) (l d n : ℕ) :=
  Vec d × (B × Vec l) × ℝ × Vec n

/-- Radius and angle of the horizontal parametrization, and the normal
component expressed in the fixed normal fiber of the reference chart. -/
abbrev UnitAnnulusSliceUnknowns (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) :=
  ℝ × Vec l × sphericalNormalFiber Γ (A.param i p₀)

/-- The horizontal graph argument formed from the unknown radius and angle
and the prescribed spine point. -/
noncomputable def unitAnnulusHorizontalArgsL (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) :
    UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀ →L[ℝ]
      ℝ × Vec l × Vec n :=
  let E := UnitAnnulusSliceParameters B l d n
  let N := ↥(sphericalNormalFiber Γ (A.param i p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let params := fst ℝ E X
  let unknowns := snd ℝ E X
  let tail := (snd ℝ (Vec d) ((B × Vec l) × ℝ × Vec n)).comp params
  let ry := (snd ℝ (B × Vec l) (ℝ × Vec n)).comp tail
  let y := (snd ℝ ℝ (Vec n)).comp ry
  let qv := (snd ℝ ℝ (Vec l × N)).comp unknowns
  let q := (fst ℝ (Vec l) N).comp qv
  ((fst ℝ ℝ (Vec l × N)).comp unknowns).prod (q.prod y)

/-- Residual of the actual slice intersection equation in one chart. The
horizontal parametrization is the model cone plus the chart perturbation
`u`. The two normal transports map the fixed coordinate into the reference
normal fiber at the prescribed angle and then into the deformed normal fiber. -/
noncomputable def unitAnnulusIntersectionResidual
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (u : ℝ × Vec l × Vec n → Vec d)
    (w : UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀) : Vec d :=
  w.2.1 • (A.param i w.2.2.1).val + u (w.2.1, w.2.2.1, w.1.2.2.2) -
    (w.1.1 + w.1.2.2.1 • Θ w.1.2.1 +
      T w.1.2.1 (unitAnnulusBaseNormalCoordinates A i p₀ w.1.2.1.2 w.2.2.2.val))

omit [CompleteSpace B] in
/-- A chart perturbation enters the intersection residual additively at the horizontal argument. -/
theorem unitAnnulusIntersectionResidual_eq_model_add
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (u : ℝ × Vec l × Vec n → Vec d)
    (w : UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀) :
    unitAnnulusIntersectionResidual A i p₀ Θ T u w =
      unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d) w +
        u (unitAnnulusHorizontalArgsL A i p₀ w) := by
  change w.2.1 • (A.param i w.2.2.1).val + u (w.2.1, w.2.2.1, w.1.2.2.2) - _ =
    w.2.1 • (A.param i w.2.2.1).val + 0 - _ + u (w.2.1, w.2.2.1, w.1.2.2.2)
  abel

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 85000 in
omit [CompleteSpace B] in
/-- An open chart neighborhood for the smooth model residual, with its invertible
unknown derivative at the model center and its horizontal arguments inside the prescribed domain. -/
private theorem exists_unitAnnulusModelNeighborhood_with_derivative
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T
      (0 : (ℝ × Vec l × Vec n) → Vec d)
    ∃ (V : Set (Vec l)) (W : Set (E × X)) (L : X ≃L[ℝ] Vec d),
      IsOpen V ∧ V ⊆ (A.param i).source ∧ IsOpen W ∧ (e₀, z₀) ∈ W ∧
      (∀ w ∈ W, w.2 ∈ ball z₀ Rmax ∧ w.1.2.1 ∈ U ×ˢ V ∧ 0 < w.1.2.2.1 ∧
        0 < w.2.1 ∧ w.2.2.1 ∈ (A.param i).source ∧ unitAnnulusHorizontalArgsL A i p₀ w ∈ G) ∧
      (∀ p ∈ V, ∃ Q : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (Q v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val) ∧
      ContDiffOn ℝ ∞ F₀ W ∧ F₀ (e₀, z₀) = 0 ∧
      (fderiv ℝ F₀ (e₀, z₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) ∧
        (L : X →L[ℝ] Vec d) = unitAnnulusModelIntersectionL A i p₀ r₀ := by
  let E := UnitAnnulusSliceParameters B l d n
  let N := ↥(sphericalNormalFiber Γ (A.param i p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let _ : NormedAddCommGroup N := Submodule.normedAddCommGroup (sphericalNormalFiber Γ (A.param i p₀))
  let _ : NormedSpace ℝ N := Submodule.normedSpace (sphericalNormalFiber Γ (A.param i p₀))
  let _ : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  let _ : NormedAddCommGroup X := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ X := Prod.normedSpace
  let _ : NormedAddCommGroup E := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ E := Prod.normedSpace
  let lift : E × X →L[ℝ] ℝ × Vec l × Vec n := unitAnnulusHorizontalArgsL A i p₀
  obtain ⟨V, hV, hpV, hVS, hQ, hFiber⟩ :=
    exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  let O : Set E := univ ×ˢ ((U ×ˢ V) ×ˢ (Ioi 0 ×ˢ univ))
  let S : Set X := (Ioi 0 ×ˢ ((A.param i).source ×ˢ univ)) ∩ ball z₀ Rmax
  let W := (O ×ˢ S) ∩ lift ⁻¹' G
  have hO : IsOpen O := isOpen_univ.prod ((hU.prod hV).prod (isOpen_Ioi.prod isOpen_univ))
  have hS : IsOpen S := (isOpen_Ioi.prod ((A.param i).open_source.prod isOpen_univ)).inter isOpen_ball
  have hW : IsOpen W := (hO.prod hS).inter (hG.preimage lift.continuous)
  have hcenter : (e₀, z₀) ∈ W :=
    ⟨⟨⟨mem_univ _, ⟨⟨h0, hpV⟩, ⟨hr₀, mem_univ _⟩⟩⟩,
      ⟨⟨hr₀, hp₀, mem_univ _⟩, mem_ball_self hRmax⟩⟩, hG₀⟩
  let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T
    (0 : (ℝ × Vec l × Vec n) → Vec d)
  have hF (w : E × X) (hw : w ∈ W) : ContDiffAt ℝ ∞ F₀ w := by
    have hE : ContDiffAt ℝ ∞ (Prod.fst : E × X → Vec d × (B × Vec l) × ℝ × Vec n) w :=
      contDiffAt_fst
    have hX : ContDiffAt ℝ ∞ (Prod.snd : E × X → ℝ × Vec l × N) w := contDiffAt_snd
    have hbp := hE.snd.fst
    have hq := hX.snd.fst
    have hN : ContDiffAt ℝ ∞ (fun v : N => v.val) w.2.2.2 :=
      (Submodule.subtypeL (sphericalNormalFiber Γ (A.param i p₀))).contDiff.contDiffAt
    have hNV := hN.comp w hX.snd.snd
    have hbpW : w.1.2.1 ∈ U ×ˢ (A.param i).source :=
      ⟨hw.1.1.2.1.1, hVS hw.1.1.2.1.2⟩
    have hΘw := ((hΘ _ hbpW).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hbpW)).comp w hbp
    have hTw := ((hT _ hbpW).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hbpW)).comp w hbp
    have hQw := ((hQ _ hw.1.1.2.1.2).contDiffAt (hV.mem_nhds hw.1.1.2.1.2)).comp w hbp.snd
    have hChart : ContDiffOn ℝ ∞ (fun q => (A.param i q).val) (A.param i).source :=
      contDiffOn_infty.mpr (fun m => A.smooth_param i m)
    have hChartw := ((hChart _ hw.1.2.1.2.1).contDiffAt
      ((A.param i).open_source.mem_nhds hw.1.2.1.2.1)).comp w hq
    change ContDiffAt ℝ ∞ (fun z : E × X =>
      z.2.1 • (A.param i z.2.2.1).val + (0 : Vec d) -
        (z.1.1 + z.1.2.2.1 • Θ z.1.2.1 +
          T z.1.2.1 (unitAnnulusBaseNormalCoordinates A i p₀ z.1.2.1.2 z.2.2.2.val))) w
    simpa only [add_zero, Function.comp_apply, Pi.smul_apply'] using
      (hX.fst.smul hChartw).sub
        ((hE.fst.add (hE.snd.snd.fst.smul hΘw)).add (hTw.clm_apply (hQw.clm_apply hNV)))
  have hF₀ : ContDiffOn ℝ ∞ F₀ W := fun w hw => (hF w hw).contDiffWithinAt
  have hF₀zero : F₀ (e₀, z₀) = 0 := by
    simp [F₀, unitAnnulusIntersectionResidual, e₀, z₀, hΘ₀, hT₀]
  let J := unitAnnulusModelIntersectionL A i p₀ r₀
  have hJ := unitAnnulusModelIntersectionL_bijective A hsphere hp₀ hr₀
  let L : X ≃L[ℝ] Vec d :=
    ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hJ.1) (LinearMap.range_eq_top.mpr hJ.2)
  have hModel : (fderiv ℝ F₀ (e₀, z₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) := by
    have hRestrict : HasFDerivAt (fun z : X => F₀ (e₀, z))
        ((fderiv ℝ F₀ (e₀, z₀)).comp (inr ℝ E X)) z₀ :=
      (((hF (e₀, z₀) hcenter).differentiableAt (by simp)).hasFDerivAt).comp z₀
        (hasFDerivAt_prodMk_right e₀ z₀)
    have hAt : HasFDerivAt (fun z : X =>
        (z.1 • (A.param i z.2.1).val - z.2.2.val) - r₀ • (A.param i p₀).val) J z₀ :=
      (hasFDerivAt_unitAnnulusModelIntersection A hp₀ r₀).sub_const _
    have hEq : (fun z : X => F₀ (e₀, z)) = fun z : X =>
        (z.1 • (A.param i z.2.1).val - z.2.2.val) - r₀ • (A.param i p₀).val := by
      funext z
      simp only [F₀, unitAnnulusIntersectionResidual, e₀, Pi.zero_apply, add_zero, zero_add,
        hΘ₀, hT₀, unitAnnulusBaseNormalCoordinates_self, one_apply_eq_self]
      abel
    rw [hEq] at hRestrict
    exact hRestrict.fderiv.symm.trans hAt.fderiv
  exact ⟨V, W, L, hV, hVS, hW, hcenter, fun _ h =>
    ⟨h.1.2.2, h.1.1.2.1, h.1.1.2.2.1, h.1.2.1.1, h.1.2.1.2.1, h.2⟩,
    hFiber, hF₀, hF₀zero, hModel, rfl⟩

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 85000 in
omit [CompleteSpace B] in
/-- An open chart neighborhood for the smooth model residual, with its invertible
unknown derivative at the model center and its horizontal arguments inside the prescribed domain. -/
theorem exists_unitAnnulusIntersectionModelNeighborhood
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T
      (0 : (ℝ × Vec l × Vec n) → Vec d)
    ∃ (V : Set (Vec l)) (W : Set (E × X)) (L : X ≃L[ℝ] Vec d),
      IsOpen V ∧ V ⊆ (A.param i).source ∧ IsOpen W ∧ (e₀, z₀) ∈ W ∧
      (∀ w ∈ W, w.2 ∈ ball z₀ Rmax ∧ w.1.2.1 ∈ U ×ˢ V ∧ 0 < w.1.2.2.1 ∧
        0 < w.2.1 ∧ w.2.2.1 ∈ (A.param i).source ∧ unitAnnulusHorizontalArgsL A i p₀ w ∈ G) ∧
      (∀ p ∈ V, ∃ Q : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (Q v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val) ∧
      ContDiffOn ℝ ∞ F₀ W ∧ F₀ (e₀, z₀) = 0 ∧
      (fderiv ℝ F₀ (e₀, z₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Vec d) := by
  obtain ⟨V,W,L,hV,hVS,hW,hcenter,hdom,hFiber,hF,h0F,hModel,_⟩ :=
    exists_unitAnnulusModelNeighborhood_with_derivative A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ Rmax hRmax
  exact ⟨V,W,L,hV,hVS,hW,hcenter,hdom,hFiber,hF,h0F,hModel⟩

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The unit-annulus intersection solve of Lemma 2.7 in a regular chart.
The parameter ball, the ball for the unknowns, and the permitted size
of the perturbation are fixed before the perturbation is chosen. The
unknown ball lies inside the prescribed larger ball.
The smooth solution is the unique zero of the actual residual on the
chosen ball in the unknowns. -/
theorem exists_contDiff_unitAnnulusSliceIntersection_within_radius_with_fderiv_close
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (Rmax : ℝ) (hRmax : 0 < Rmax) (κ : ℝ) (hκ : 0 < κ) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
    ContDiffAt ℝ ∞ F₀ (e₀, z₀) ∧
    (fderiv ℝ F₀ (e₀, z₀)).comp (inr ℝ E X) = unitAnnulusModelIntersectionL A i p₀ r₀ ∧
    ∃ (V : Set (Vec l)) (s R ε : ℝ), IsOpen V ∧ V ⊆ (A.param i).source ∧
      0 < s ∧ 0 < R ∧ 0 < ε ∧ ball z₀ R ⊆ ball z₀ Rmax ∧
      (∀ e ∈ ball e₀ s, e.2.1 ∈ U ×ˢ V ∧ 0 < e.2.2.1) ∧
      (∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R,
        0 < z.1 ∧ z.2.1 ∈ (A.param i).source ∧ (z.1, z.2.1, e.2.2.2) ∈ G) ∧
      (∀ p ∈ V, ∃ L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val) ∧
      (∀ u : ℝ × Vec l × Vec n → Vec d, ContDiffOn ℝ ∞ u G →
        (∀ w ∈ G, ‖u w‖ ≤ ε) → (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ ε) →
        let F := unitAnnulusIntersectionResidual A i p₀ Θ T u
        (∀ w ∈ ball e₀ s ×ˢ ball z₀ R,
          ContDiffAt ℝ ∞ F w ∧ ‖fderiv ℝ F w - fderiv ℝ F₀ (e₀, z₀)‖ ≤ κ) ∧
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball z₀ R ∧ F (e, g e) = 0 ∧
          ∀ z ∈ ball z₀ R, F (e, z) = 0 → z = g e) := by
  let E := UnitAnnulusSliceParameters B l d n
  let N := ↥(sphericalNormalFiber Γ (A.param i p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let _ : NormedAddCommGroup N := Submodule.normedAddCommGroup (sphericalNormalFiber Γ (A.param i p₀))
  let _ : NormedSpace ℝ N := Submodule.normedSpace (sphericalNormalFiber Γ (A.param i p₀))
  let _ : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  let _ : NormedAddCommGroup X := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ X := Prod.normedSpace
  let _ : NormedAddCommGroup E := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ E := Prod.normedSpace
  let lift : E × X →L[ℝ] ℝ × Vec l × Vec n := unitAnnulusHorizontalArgsL A i p₀
  let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T
    (0 : (ℝ × Vec l × Vec n) → Vec d)
  obtain ⟨V, W, L, hV, hVS, hW, hcenter, hDomain, hFiber, hF₀, hF₀zero, hModel,hModelL⟩ :=
    exists_unitAnnulusModelNeighborhood_with_derivative A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ Rmax hRmax
  have hLift : MapsTo lift W G := fun w hw => (hDomain w hw).2.2.2.2.2
  obtain ⟨s, R, ε, hs, hR, hε, hSub, hSolve⟩ :=
    exists_contDiff_implicitGraph_of_small_pulledBack_perturbation_with_fderiv_close F₀ L lift e₀ z₀ hW hcenter
      hF₀ hF₀zero hModel hG hLift hκ
  refine ⟨hF₀.contDiffAt (hW.mem_nhds hcenter), hModel.trans hModelL, V, s, R, ε, hV, hVS, hs, hR, hε, ?_, ?_, ?_, hFiber, ?_⟩
  · intro z hz
    exact (hDomain _ (hSub (show (e₀, z) ∈ ball e₀ s ×ˢ ball z₀ R from ⟨mem_ball_self hs, hz⟩))).1
  · intro e he
    have hv := hDomain _ (hSub (show (e, z₀) ∈ ball e₀ s ×ˢ ball z₀ R from ⟨he, mem_ball_self hR⟩))
    exact ⟨hv.2.1, hv.2.2.1⟩
  · intro e he z hz
    exact (hDomain _ (hSub (show (e, z) ∈ ball e₀ s ×ˢ ball z₀ R from ⟨he, hz⟩))).2.2.2
  · intro u hu hu₀ huD
    obtain ⟨hDeriv, g, hg, hGraph⟩ := hSolve u hu hu₀ huD
    have hResidual (w : E × X) :
        F₀ w + u (lift w) = unitAnnulusIntersectionResidual A i p₀ Θ T u w :=
      (unitAnnulusIntersectionResidual_eq_model_add A i p₀ Θ T u w).symm
    have hResidualFun : (fun w => F₀ w + u (lift w)) =
        unitAnnulusIntersectionResidual A i p₀ Θ T u := funext hResidual
    refine ⟨?_, g, hg, fun e he => ?_⟩
    · rw [← hResidualFun]
      exact hDeriv
    · obtain ⟨hIn, hZero, hUnique⟩ := hGraph e he
      exact ⟨hIn, (hResidual (e, g e)).symm.trans hZero,
        fun z hz hZ => hUnique z hz ((hResidual (e, z)).trans hZ)⟩

/-- The chart intersection in a prescribed unknown radius. -/
theorem exists_contDiff_unitAnnulusSliceIntersection_within_radius
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    ∃ (V : Set (Vec l)) (s R ε : ℝ), IsOpen V ∧ V ⊆ (A.param i).source ∧
      0 < s ∧ 0 < R ∧ 0 < ε ∧ ball z₀ R ⊆ ball z₀ Rmax ∧
      (∀ e ∈ ball e₀ s, e.2.1 ∈ U ×ˢ V ∧ 0 < e.2.2.1) ∧
      (∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R,
        0 < z.1 ∧ z.2.1 ∈ (A.param i).source ∧ (z.1, z.2.1, e.2.2.2) ∈ G) ∧
      (∀ p ∈ V, ∃ L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val) ∧
      (∀ u : ℝ × Vec l × Vec n → Vec d, ContDiffOn ℝ ∞ u G →
        (∀ w ∈ G, ‖u w‖ ≤ ε) → (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ ε) →
        let F := unitAnnulusIntersectionResidual A i p₀ Θ T u
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball z₀ R ∧ F (e, g e) = 0 ∧
          ∀ z ∈ ball z₀ R, F (e, z) = 0 → z = g e) := by
  obtain ⟨_, _, V, s, R, ε, hV, hVS, hs, hR, hε, hRadius, hParams, hUnknowns, hFiber, hSolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection_within_radius_with_fderiv_close A hsphere i p₀ hp₀
      r₀ hr₀ y₀ Θ T hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ Rmax hRmax 1 one_pos
  exact ⟨V, s, R, ε, hV, hVS, hs, hR, hε, hRadius, hParams, hUnknowns, hFiber,
    fun u hu huv hud => (hSolve u hu huv hud).2⟩

/-- The unit-annulus intersection solve of Lemma 2.7 in a regular chart,
with one parameter ball, one ball for the unknowns, and uniform smallness
bounds for the horizontal perturbation. -/
theorem exists_contDiff_unitAnnulusSliceIntersection
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    ∃ (V : Set (Vec l)) (s R ε : ℝ), IsOpen V ∧ V ⊆ (A.param i).source ∧
      0 < s ∧ 0 < R ∧ 0 < ε ∧
      (∀ e ∈ ball e₀ s, e.2.1 ∈ U ×ˢ V ∧ 0 < e.2.2.1) ∧
      (∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R,
        0 < z.1 ∧ z.2.1 ∈ (A.param i).source ∧ (z.1, z.2.1, e.2.2.2) ∈ G) ∧
      (∀ p ∈ V, ∃ L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val) ∧
      (∀ u : ℝ × Vec l × Vec n → Vec d, ContDiffOn ℝ ∞ u G →
        (∀ w ∈ G, ‖u w‖ ≤ ε) → (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ ε) →
        let F := unitAnnulusIntersectionResidual A i p₀ Θ T u
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball z₀ R ∧ F (e, g e) = 0 ∧
          ∀ z ∈ ball z₀ R, F (e, z) = 0 → z = g e) := by
  obtain ⟨V, s, R, ε, hV, hVS, hs, hR, hε, _, hParams, hUnknowns, hFiber, hSolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection_within_radius A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ 1 zero_lt_one
  exact ⟨V, s, R, ε, hV, hVS, hs, hR, hε, hParams, hUnknowns, hFiber, hSolve⟩

end Schauder.Analyticity
