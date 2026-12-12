import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionCover
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionLocal
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionNormal
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionInterpolation

/-! # Fixed-trial comparison of the physical normal intersections on an annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [CompleteSpace B]

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 3000000 in
/-- The actual moving intersection gives comparison charts with controlled
physical displacements and roots in a prescribed physical uniqueness ball. -/
theorem nonempty_unitAnnulusPhysicalComparisonChart
    (i : Fin A.count) (x : ℝ × Vec l × Vec n) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hp : x.2.1 ∈ (A.param i).source) (hr : 0 < x.1)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ) (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T) (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, A.param i x.2.1) = (A.param i x.2.1).val) (hT₀ : T (0, A.param i x.2.1) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hxG : x ∈ G)
    {η : ℝ} (hη : 0 < η) (H : ℕ → ℝ) (hH : ∀ m, 0 ≤ H m) :
    Nonempty (UnitAnnulusPhysicalComparisonChart A i x Θ T G η H) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i x.2.1
  let _ : NormedAddCommGroup E := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ E := Prod.normedSpace
  let _ : NormedAddCommGroup X := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ X := Prod.normedSpace
  let e₀ := unitAnnulusSliceModelParameters B (d := d) x
  obtain ⟨r, hr', hdec⟩ := exists_unitAnnulusTrialDecodeRadius (B := B) A i x hsphere hp hη
  obtain ⟨s, R, ρ, ε, K, hs, _, _, hε, _, hdom, hsolve⟩ :=
    exists_unitAnnulusMovingIntersectionComparison A hsphere i x.2.1 hp x.1 hr x.2.2
      (unitAnnulusAngularChartField A i Θ) (unitAnnulusAngularChartField A i T)
      hU h0 hΘ hT hΘ₀ hT₀ hG hxG r hr'
  obtain ⟨C, hC, hPath⟩ := hsolve H hH
  obtain ⟨rν, hrν, hν⟩ := exists_unitAnnulusNormalDisplacementHolderBound (B := B) (n := n) A i x.2.1 hsphere hp
  choose M hM hnorm using hν
  obtain ⟨V,hV,hpV,_,hQ,_⟩ := exists_unitAnnulusBaseNormalCoordinates A i x.2.1 hsphere hp
  obtain ⟨rQ,hrQ,hQV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hpV)
  let s' := min s (min r (min rν rQ))
  have hsub : ball e₀ s' ⊆ ball e₀ s := ball_subset_ball (min_le_left _ _)
  refine ⟨⟨s', ε, fun m => M m * C (m + 1), lt_min hs (lt_min hr' (lt_min hrν hrQ)), hε,
    fun m => mul_nonneg (hM m) (hC _), ?_, ?_⟩⟩
  · have hAngle : ContDiff ℝ ∞ (fun e : E => e.2.1.2) := contDiff_snd.fst.snd
    exact hQ.comp hAngle.contDiffOn (fun e he => hQV
      (unitAnnulusSliceParameters_angle_mem_closedBall (e₀ := e₀) (e := e) he
        ((min_le_right s _).trans ((min_le_right r _).trans (min_le_right rν rQ)))))
  intro h₀ h₁ hh₀ hh₁ a ha hJ
  let u₀ := unitAnnulusHorizontalChartField A i h₀
  let u₁ := unitAnnulusHorizontalChartField A i h₁
  obtain ⟨P, hP⟩ := hPath u₀ u₁ a ha.1 ha.2 hh₀.1 hh₁.1
    (fun w hw => ⟨hh₀.2.1 w hw, hh₀.2.2 w hw⟩)
    (fun w hw => ⟨hh₁.2.1 w hw, hh₁.2.2 w hw⟩) hJ
  have hSmooth : ContDiffOn ℝ ∞ P.graph (Ioo (-1 : ℝ) 2 ×ˢ ball e₀ s') :=
    P.smooth.mono (fun _ hp => ⟨hp.1, hsub hp.2⟩)
  refine ⟨P.graph, hSmooth, ?_, ?_⟩
  · intro t ht e he
    let z := P.graph (t,e)
    have hz := P.root t ht e (hsub he)
    have hv := hdec e (ball_subset_ball ((min_le_right s _).trans (min_le_left r (min rν rQ))) he) z
      (hdom e (hsub he) z hz.1).1
    exact ⟨hv.1, hv.2, hz.2.1⟩
  · intro m γ hγ hγ'
    have hsmooth (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
        ContDiffOn ℝ ∞ (fun e => P.graph (t,e)) (ball e₀ s') :=
      hSmooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun e he => ⟨ht, he⟩)
    have hAngle (e : E) (he : e ∈ ball e₀ s') : e.2.1.2 ∈ closedBall x.2.1 rν :=
      unitAnnulusSliceParameters_angle_mem_closedBall (e₀ := e₀) (e := e) he
        ((min_le_right s _).trans ((min_le_right r _).trans (min_le_left rν rQ)))
    have hBound := hP (m+1) γ hγ hγ'
    have h := hnorm m e₀ s' (fun e => P.graph (0,e)) (fun e => P.graph (1,e))
      γ (C (m+1)*a) hAngle hγ hγ' (mul_nonneg (hC _) ha.1)
      (hsmooth 0 (by constructor <;> norm_num)) (hsmooth 1 (by constructor <;> norm_num))
      ⟨fun j hj e he => hBound.1 j hj e (hsub he),
        fun e he f hf => hBound.2 e (hsub he) f (hsub hf)⟩
    simpa only [unitAnnulusTrialDisplacement, unitAnnulusDecodeIntersectionRoot, Pi.sub_def, e₀, mul_assoc] using h.2.2

/-- The compact annulus has a finite comparison atlas whose constants precede
both heights and whose common physical uniqueness radius identifies overlaps. -/
theorem nonempty_unitAnnulusPhysicalComparisonAtlas
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j, ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
      (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j, ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
      (U ×ˢ (A.param (C.index j)).source))
    (hmodel : ∀ θ : Γ, Θ (0,θ) = θ.val ∧ T (0,θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j (1/2) 2 1 ⊆ G j)
    (H : ℕ → ℝ) (hH : ∀ j, 0 ≤ H j) :
    Nonempty (UnitAnnulusPhysicalComparisonAtlas C Θ T G H) := by
  obtain ⟨ε,η,hε,hη,hRoot⟩ := exists_uniform_unitAnnulusSliceIntersection_on_angular_overlaps
    C hsphere (1/2) 2 1 (by norm_num) Θ T hU h0 hΘ hT hmodel G hG hCore
  have hloc (j : Fin C.count) (c : unitAnnulusClosedChartCore C j (1/2) 2 1) :
      Nonempty (UnitAnnulusPhysicalComparisonChart A (C.index j) c.val Θ T (G j) η H) := by
    obtain ⟨hr,hp⟩ := unitAnnulusClosedChartCore_pos_source C j (by norm_num) c.property
    exact nonempty_unitAnnulusPhysicalComparisonChart (C.index j) c.val hsphere hp hr Θ T
      hU h0 (hΘ j) (hT j) (hmodel _).1 (hmodel _).2 (hG j) (hCore j c.property) hη H hH
  obtain ⟨P,chart,δ,D,hδ,hD,hBounds,hCover⟩ :=
    exists_finite_unitAnnulusPhysicalComparisonCharts C (1/2) 2 1 Θ T G η H hloc
  let μ := min δ (ε/3)
  have hμ : 0 < μ := lt_min hδ (by positivity)
  have hμε : 3*μ ≤ ε := by dsimp [μ]; linarith only [min_le_right δ (ε/3)]
  have hμε' : μ ≤ ε := by linarith only [hμε,hμ]
  refine ⟨⟨η,μ,D,hη,hμ,hD,P,chart,fun j c hc =>
    ⟨(min_le_left _ _).trans (hBounds j c hc).1,(hBounds j c hc).2⟩,?_,?_⟩⟩
  · intro j x hx
    obtain ⟨c,hc,hc'⟩ := hCover j x hx
    exact ⟨c,hc,fun a b ha hb => hc' a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))⟩
  · intro h₀ h₁ hsmall t ht x hx a b ha hb
    exact hRoot x hx (unitAnnulusInterpolateHeight h₀ h₁ t)
      (fun j => ((hsmall j).1.interpolate_Ioo (hsmall j).2 (hG j) hμ.le ht).mono hμε)
      a b (ha.trans_le hμε') (hb.trans_le hμε')

end Schauder.Analyticity
