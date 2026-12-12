import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonAtlas
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularChartJets

/-! # Uniform ordinary mixed angular and trial jets of the reference endpoint -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
variable {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}

private theorem zeroChartSmall (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (j : Fin C.count) : UnitAnnulusHorizontalChartSmall A (C.index j) (G j)
      (0 : UnitAnnulusPhysicalBase Γ n → Vec d) D.threshold := by
  refine ⟨contDiffOn_const, fun _ _ => ?_, fun w _ => ?_⟩
  · change ‖(0 : Vec d)‖ ≤ D.threshold
    simpa only [norm_zero] using D.threshold_pos.le
  · change ‖fderiv ℝ (fun _ : ℝ × Vec l × Vec n => (0 : Vec d)) w‖ ≤ _
    simpa only [fderiv_fun_const, Pi.zero_apply, norm_zero] using D.threshold_pos.le

private theorem zeroChartJet (i : Fin A.count) (k : ℕ) (w : ℝ × Vec l × Vec n) :
    iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A i (0 : UnitAnnulusPhysicalBase Γ n → Vec d)) w = 0 := by
  change iteratedFDeriv ℝ k (fun _ : ℝ × Vec l × Vec n => (0 : Vec d)) w = 0
  rw [iteratedFDeriv_fun_zero]
  rfl

private theorem realizesFromZero (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (hH : ∀ k, 0 ≤ H k) (h : UnitAnnulusPhysicalBase Γ n → Vec d)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h D.threshold)
    (hJ : ∀ j k w, w ∈ G j →
      ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) h) w‖ ≤ H k) :
    D.Realizes 0 h 1 := by
  apply D.compare 0 h (fun j => ⟨zeroChartSmall D j, hsmall j⟩) ⟨zero_le_one, le_rfl⟩
  intro j k w hw
  rw [zeroChartJet, norm_zero]
  refine ⟨hH k, ?_⟩
  simpa only [show unitAnnulusHorizontalChartField A (C.index j)
    (0 : UnitAnnulusPhysicalBase Γ n → Vec d) = 0 from rfl, sub_zero, mul_one] using hJ j k w hw

private theorem chartNormals_eventuallyEq
    {u₀ u₁ v₀ v₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a b t s : ℝ}
    (F : UnitAnnulusGaugeEndpointFields D u₀ u₁ a) (P : UnitAnnulusGaugeEndpointFields D v₀ v₁ b)
    (hu : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₁ D.threshold)
    (ht : t ∈ Ioo (-1 : ℝ) 2) (hs : s ∈ Ioo (-1 : ℝ) 2)
    (hheight : (fun w => (1-t) • u₀ w + t • u₁ w) = (fun w => (1-s) • v₀ w + s • v₁ w))
    (j : Fin C.count) (e : UnitAnnulusSliceParameters B l d n)
    (he : (e.1, e.2.1.1, e.2.2) ∈ unitAnnulusGaugeInterior D.threshold) :
    unitAnnulusRootNormalChart A (C.index j) F.root t =ᶠ[𝓝 e]
      unitAnnulusRootNormalChart A (C.index j) P.root s := by
  let trial (p : UnitAnnulusSliceParameters B l d n) : UnitAnnulusGaugeParameters B d n :=
    (p.1, p.2.1.1, p.2.2)
  have htrial : Continuous trial := by dsimp [trial]; fun_prop
  filter_upwards [((isOpen_unitAnnulusGaugeInterior D.threshold).preimage htrial).mem_nhds he] with p hp
  change trial p ∈ unitAnnulusGaugeInterior D.threshold at hp
  let x := unitAnnulusTrialBase A (C.index j) p
  have hx : x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    ⟨⟨hp.2.2.1.1.le, hp.2.2.1.2.le⟩, mem_univ _, ball_subset_closedBall hp.2.2.2⟩
  have h₁ := mem_ball_zero_iff.mp hp.1
  have h₂ := mem_ball_zero_iff.mp hp.2.1
  have hF := F.isRoot t ht x hx p.1 p.2.1.1 h₁ h₂
  have hP := P.isRoot s hs x hx p.1 p.2.1.1 h₁ h₂
  rw [← hheight] at hP
  exact congrArg (fun z : UnitAnnulusPhysicalRoot Γ => z.2.2)
    ((D.root u₀ u₁ hu t ht x hx p.1 p.2.1.1 h₁ h₂).unique hF hP)

set_option cleanup.letToHave false in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- On the normalized radial and spine annulus, all mixed chart derivatives of the
physical reference normal have ordinary bounds uniform in the input heights,
the translation, the trial label, and the angular chart core. -/
theorem UnitAnnulusPhysicalComparisonAtlas.exists_ordinaryAngularChartJetBoundOnBase
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) [ProperSpace B] (hH : ∀ m, 0 ≤ H m) :
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧
      ∀ (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ),
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
          UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold) →
        (∀ j m w, w ∈ G j →
          ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (C.index j) h₀) w‖ ≤ H m) →
        (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a) →
        ∀ (j : Fin C.count) (t : Vec d × B), ‖t‖ ≤ D.threshold / 2 →
          ∀ b ∈ unitAnnulusNormalizedBase n, ∀ p ∈ closedBall (C.center j) (C.radius j), ∀ m,
            ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) F.root 0)
              (t.1, (t.2, p), b)‖ ≤ M m := by
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  let S : Set (Point n) := Icc (3/4) (3/2) ×ˢ closedBall 0 (1/2)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcore {b : Point n} (hb : b ∈ S) :
      b.1 ∈ Ioo (1/2 : ℝ) 2 ∧ b.2 ∈ ball 0 1 :=
    ⟨⟨lt_of_lt_of_le (by norm_num) hb.1.1, lt_of_le_of_lt hb.1.2 (by norm_num)⟩,
      closedBall_subset_ball (by norm_num : (1/2 : ℝ) < 1) hb.2⟩
  have htr (t : Vec d × B) (ht : ‖t‖ ≤ D.threshold / 2) :
      ‖t.1‖ < D.threshold ∧ ‖t.2‖ < D.threshold := by
    have hlt := ht.trans_lt (half_lt_self D.threshold_pos)
    exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
  have hO := realizesFromZero D hH 0 (zeroChartSmall D) (fun j m w _ => by
    rw [zeroChartJet, norm_zero]; exact hH m)
  obtain ⟨Z⟩ := hO.exists_gaugeEndpointFields
  let e (w : (Vec d × B) × Vec l × Point n) : UnitAnnulusSliceParameters B l d n :=
    (w.1.1, (w.1.2, w.2.1), w.2.2)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hBase (j : Fin C.count) (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧
      ∀ (t : Vec d × B), ‖t‖ ≤ D.threshold / 2 → ∀ p ∈ closedBall (C.center j) (C.radius j), ∀ b ∈ S,
        ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) Z.root 0) (e (t,p,b))‖ ≤ R := by
    let K := closedBall (0 : Vec d × B) (D.threshold / 2) ×ˢ (closedBall (C.center j) (C.radius j) ×ˢ S)
    have hK : IsCompact K := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod hS)
    have hc : ContinuousOn
        (fun w => iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) Z.root 0) (e w)) K := by
      intro w hw
      obtain ⟨ha,hb⟩ := htr w.1 (mem_closedBall_zero_iff.mp hw.1)
      have hs := (hO.chartJets Z (fun j => ⟨zeroChartSmall D j, zeroChartSmall D j⟩)
        j (e w) ha hb hw.2.1 (hcore hw.2.2).1 (hcore hw.2.2).2).1 0 ht₀
      exact ((hs.continuousAt_iteratedFDeriv (k := m) (by simp)).comp he.continuousAt).continuousWithinAt
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max 0 R, le_max_left _ _, fun t ht p hp b hb =>
      (hR (t,p,b) ⟨mem_closedBall_zero_iff.mpr ht,hp,hb⟩).trans (le_max_right _ _)⟩
  choose R hR hmodel using hBase
  refine ⟨fun m => D.bound m + ∑ j, R j m, fun m => add_nonneg (D.bound_nonneg m)
    (Finset.sum_nonneg (fun j _ => hR j m)), ?_⟩
  intro h₀ h₁ a hsmall hJ F
  have hP := realizesFromZero D hH h₀ (fun j => (hsmall j).1) hJ
  obtain ⟨P⟩ := hP.exists_gaugeEndpointFields
  have hPsmall (j : Fin C.count) := And.intro (zeroChartSmall D j) (hsmall j).1
  intro j t ht b hbS p hp m
  have hbK : b ∈ S := ⟨⟨hbS.1.1.le,hbS.1.2.le⟩,ball_subset_closedBall hbS.2⟩
  obtain ⟨hr,hy⟩ := hcore hbK
  obtain ⟨ha,hb⟩ := htr t ht
  let x := e (t,p,b)
  have hx : (x.1, x.2.1.1, x.2.2) ∈ unitAnnulusGaugeInterior D.threshold :=
    ⟨mem_ball_zero_iff.mpr ha, mem_ball_zero_iff.mpr hb, hr, hy⟩
  have h₀Z := chartNormals_eventuallyEq P Z hPsmall ht₀ ht₀ (by simp) j x hx
  have h₀P := chartNormals_eventuallyEq F P hsmall ht₀ ht₁ (by simp) j x hx
  let f := unitAnnulusRootNormalChart A (C.index j) P.root
  obtain ⟨hs, hd⟩ := hP.chartJets P hPsmall j x ha hb hp hr hy
  have hsplit : iteratedFDeriv ℝ m (f 1) x =
      iteratedFDeriv ℝ m (f 1 - f 0) x + iteratedFDeriv ℝ m (f 0) x := by
    rw [iteratedFDeriv_sub_apply ((hs 1 ht₁).of_le (by simp)) ((hs 0 ht₀).of_le (by simp)),
      sub_add_cancel]
  change ‖iteratedFDeriv ℝ m _ x‖ ≤ _
  rw [(h₀P.iteratedFDeriv ℝ m).eq_of_nhds, hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add (by simpa only [mul_one] using hd m)
  change ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) P.root 0) x‖ ≤ _
  rw [(h₀Z.iteratedFDeriv ℝ m).eq_of_nhds]
  exact (hmodel j m t ht p hp b hbK).trans (Finset.single_le_sum (fun i _ => hR i m) (Finset.mem_univ j))

/-- The ordinary reference jet bound specialized to the unit slice. -/
theorem UnitAnnulusPhysicalComparisonAtlas.exists_ordinaryAngularChartJetBound
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) [ProperSpace B] (hH : ∀ m, 0 ≤ H m) :
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧
      ∀ (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ),
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
          UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold) →
        (∀ j m w, w ∈ G j →
          ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (C.index j) h₀) w‖ ≤ H m) →
        (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a) →
        ∀ (j : Fin C.count) (t : Vec d × B), ‖t‖ ≤ D.threshold / 2 →
          ∀ p ∈ closedBall (C.center j) (C.radius j), ∀ m,
            ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) F.root 0)
              (t.1, (t.2, p), 1, 0)‖ ≤ M m := by
  obtain ⟨M,hM,h⟩ := D.exists_ordinaryAngularChartJetBoundOnBase hH
  refine ⟨M,hM,fun u v a hs hj F j t ht => h u v a hs hj F j t ht (1,0) ?_⟩
  exact ⟨⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩

end Schauder.Analyticity
