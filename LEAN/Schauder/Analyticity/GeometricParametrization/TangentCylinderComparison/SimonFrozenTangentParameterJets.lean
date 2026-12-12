import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalTangentDifference
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedTraceAnalyticJets

/-! # Spatial jets of tilted tangent cylinders as the cylinder parameters vary -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

open private tiltTranspose rotationBlock from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation
open private contDiffAt_spatialJet from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem eventually_contDiffAt_tangentHorizontalLinearMap (d n : ℕ) :
    ∀ᶠ L : Vec n →L[ℝ] Vec d in 𝓝 0, ContDiffAt ℝ ∞ tangentHorizontalLinearMap L := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  let _ : CompleteSpace (Vec n →L[ℝ] Vec n) := ContinuousLinearMap.instCompleteSpace
  obtain ⟨r, hr, hR⟩ := exists_pos_analyticOnNhd_horizontalStraighteningMap d n
  obtain ⟨s, hs, hS⟩ := exists_pos_analyticOnNhd_horizontalStraighteningMap n d
  have ht : Tendsto (tiltTranspose (n := n) (d := d)) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (tiltTranspose (n := n) (d := d)).continuous.continuousAt.tendsto (x := 0)
  filter_upwards [ball_mem_nhds (0 : Vec n →L[ℝ] Vec d) hr, ht (ball_mem_nhds _ hs)] with L hL hLt
  let U (M : Vec n →L[ℝ] Vec d) :=
    (rotationBlock M).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec n))
  let V (M : Vec n →L[ℝ] Vec d) :=
    (rotationBlock (tiltTranspose M)).comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec n))
  have hU : ContDiffAt ℝ ∞ U L := (hR L hL).contDiffAt.clm_comp contDiffAt_const
  have hV : ContDiffAt ℝ ∞ V L := ((hS _ hLt).contDiffAt.comp L
    ((tiltTranspose (n := n) (d := d)).contDiff.contDiffAt)).clm_comp contDiffAt_const
  have hUV := (hU.add (contDiffAt_id.clm_comp hV)).prodMk
    (hV.sub (tiltTranspose.contDiff.contDiffAt.clm_comp hU))
  have hRot : ContDiffAt ℝ ∞ spineRotationCLM L := by
    apply (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp L hUV
  exact (contDiffAt_const.sub (contDiffAt_id.clm_comp contDiffAt_const)).clm_comp
    (hRot.clm_comp contDiffAt_const)

/-- Horizontal height of a tangent cylinder, in a fixed angular chart. -/
noncomputable def frozenTangentHeightChart
    (A : LinkAtlas l Γ) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (i : Fin A.count) (t : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)) :
    ℝ × Vec l × Vec n → Vec d :=
  unitAnnulusHorizontalChartField A i (tangentHorizontalHeight t.1 (linkDirection (v t.2)))

private theorem frozenTangentHeightChart_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hv : v 0 = 0) (i : Fin A.count) :
    frozenTangentHeightChart (n := n) A v i 0 = 0 := by
  funext p
  change (0 : Vec n →L[ℝ] Vec d) p.2.2 + tangentHorizontalLinearMap 0
    (p.1 • linkDirection (v 0) (A.param i p.2.1)) - p.1 • (A.param i p.2.1).val = 0
  simp [hv, linkDirection, hsphere, tangentHorizontalLinearMap_apply]

set_option cleanup.letToHave false in
set_option maxHeartbeats 800000 in
private theorem contDiffAt_frozenTangentHeightChart
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (i : Fin A.count)
    (t : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)) (p : ℝ × Vec l × Vec n)
    (hL : ContDiffAt ℝ ∞ tangentHorizontalLinearMap t.1)
    (hΘ : ContDiffAt ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (t.2,p.2.1))
    (hp : p.2.1 ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (Function.uncurry (frozenTangentHeightChart A v i)) (t,p) := by
  let P := (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)
  let X := ℝ × Vec l × Vec n
  have hu : ContDiff ℝ ∞ (fun z : P × X => z.2.2.1) := by dsimp only [P, X]; fun_prop
  have hθ := hΘ.comp (t,p) ((contDiff_snd.comp contDiff_fst).prodMk hu).contDiffAt
  have hbase := ((contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt
    ((A.param i).open_source.mem_nhds hp)).comp (t,p) hu.contDiffAt
  have htilt : ContDiff ℝ ∞ (fun z : P × X => z.1.1) := by dsimp only [P, X]; fun_prop
  have hy : ContDiff ℝ ∞ (fun z : P × X => z.2.2.2) := by dsimp only [P, X]; fun_prop
  have hr : ContDiff ℝ ∞ (fun z : P × X => z.2.1) := by dsimp only [P, X]; fun_prop
  have h₀ := htilt.contDiffAt.clm_apply (x := (t,p)) hy.contDiffAt
  have h₁ := (hL.comp (t,p) htilt.contDiffAt).clm_apply (hr.contDiffAt.smul hθ)
  have h₂ := (h₀.add h₁).sub (hr.contDiffAt.smul hbase)
  change ContDiffAt ℝ ∞ (fun z : P × X => z.1.1 z.2.2.2 +
    tangentHorizontalLinearMap z.1.1 (z.2.1 • linkDirection (v z.1.2) (A.param i z.2.2.1)) -
    z.2.1 • (A.param i z.2.2.1).val) (t,p)
  exact h₂

set_option cleanup.letToHave false in
set_option maxHeartbeats 800000 in
private theorem compact_parameter_spatialJet_bound
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} (hS : IsCompact S) (r : ℝ) (f : P → X → Y) (m : ℕ)
    (hf : ∀ t ∈ closedBall 0 r, ∀ x ∈ S, ContDiffAt ℝ ∞ (Function.uncurry f) (t,x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ closedBall 0 r, ∀ t' ∈ closedBall 0 r, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ m (f t) x - iteratedFDeriv ℝ m (f t') x‖ ≤ K * ‖t - t'‖ := by
  let J (z : P × X) := iteratedFDeriv ℝ m (f z.1) z.2
  let W := closedBall (0 : P) r ×ˢ S
  have hW : IsCompact W := (isCompact_closedBall _ _).prod hS
  have hJ (z : P × X) (hz : z ∈ W) : ContDiffAt ℝ ∞ J z :=
    contDiffAt_spatialJet (B := P) (X := X) (Y := Y) (Function.uncurry f) z (hf z.1 hz.1 z.2 hz.2) m
  obtain ⟨K,hK'⟩ := hW.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 1 J)
    (fun z hz => ((hJ z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  have hK (z : P × X) (hz : z ∈ W) : ‖fderiv ℝ J z‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_one] using hK' z hz
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro t ht t' ht' x hx
  let V := closedBall (0 : P) r ×ˢ ({x} : Set X)
  have hSub : V ⊆ W := fun z hz => ⟨hz.1, (Set.mem_singleton_iff.mp hz.2).symm ▸ hx⟩
  have hC : Convex ℝ V := (convex_closedBall ..).prod (convex_singleton x)
  have h := hC.norm_image_sub_le_of_norm_fderiv_le (f := J)
    (fun z hz => (hJ z (hSub hz)).differentiableAt (by simp))
    (fun z hz => (hK z (hSub hz)).trans (le_max_right 0 K))
    (show (t',x) ∈ V from ⟨ht', rfl⟩) (show (t,x) ∈ V from ⟨ht, rfl⟩)
  simpa only [J, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_left (norm_nonneg _)] using h

set_option cleanup.letToHave false in
/-- All spatial jets of the actual horizontal tangent-cylinder height are
Lipschitz in the pair consisting of the spine tilt and the link parameter.
The parameter ball is common to every order and every chart. At the origin
the height vanishes, so the ordinary jets are linear in parameter size. -/
theorem AnnularChartCover.exists_tangentHorizontalHeight_parameter_jet_bounds
    (C : AnnularChartCover A) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hv : v 0 = 0)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    ∃ r > 0, closedBall 0 r ⊆ U ∧ ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ t : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k), t ∈ closedBall 0 r →
      ∀ i : Fin C.count, ∀ p ∈ unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3,
        ContDiffAt ℝ ∞ (frozenTangentHeightChart A v (C.index i) t) p ∧
        (∀ m, ‖iteratedFDeriv ℝ m (frozenTangentHeightChart A v (C.index i) t) p‖ ≤ K m * ‖t‖) ∧
        ∀ t' ∈ closedBall 0 r, ∀ m,
          ‖iteratedFDeriv ℝ m (frozenTangentHeightChart A v (C.index i) t -
            frozenTangentHeightChart A v (C.index i) t') p‖ ≤ K m * ‖t-t'‖ := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let P := (Vec n →L[ℝ] Vec d) × B
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  obtain ⟨rL,hrL,hLB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (eventually_contDiffAt_tangentHorizontalLinearMap d n)
  obtain ⟨rb,hrb,hbU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  let r := min rL rb
  have hr : 0 < r := lt_min hrL hrb
  have hrU : closedBall (0 : B) r ⊆ U := (closedBall_subset_closedBall (min_le_right ..)).trans hbU
  let S (i : Fin C.count) := unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3
  let f (i : Fin C.count) := frozenTangentHeightChart (n := n) A v (C.index i)
  have hf (i : Fin C.count) (t : P) (ht : t ∈ closedBall 0 r) (p) (hp : p ∈ S i) :
      ContDiffAt ℝ ∞ (Function.uncurry (f i)) (t,p) := by
    have htn := mem_closedBall_zero_iff.mp ht
    have hLt := hLB (mem_closedBall_zero_iff.mpr
      (((norm_fst_le t).trans htn).trans (min_le_left _ _)))
    have htU := hrU (mem_closedBall_zero_iff.mpr ((norm_snd_le t).trans htn))
    have hpS := (unitAnnulusClosedChartCore_pos_source C i (by norm_num : (0 : ℝ) < 1/3) hp).2
    exact contDiffAt_frozenTangentHeightChart v (C.index i) t p hLt
      ((hΘ (C.index i)).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
        (show (t.2,p.2.1) ∈ U ×ˢ (A.param (C.index i)).source from ⟨htU,hpS⟩))) hpS
  have hSmooth (i : Fin C.count) (t : P) (ht : t ∈ closedBall 0 r) (p) (hp : p ∈ S i) :
      ContDiffAt ℝ ∞ (f i t) p := (hf i t ht p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hAll (m : ℕ) (i : Fin C.count) := compact_parameter_spatialJet_bound
    (isCompact_unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3) r (f i) m (hf i)
  choose M hM hLip using hAll
  let K (m : ℕ) := ∑ i, M m i
  have hK (m : ℕ) : 0 ≤ K m := Finset.sum_nonneg (fun i _ => hM m i)
  have hMK (m : ℕ) (i : Fin C.count) : M m i ≤ K m :=
    Finset.single_le_sum (fun j _ => hM m j) (Finset.mem_univ i)
  refine ⟨r,hr,hrU,K,hK,?_⟩
  intro t ht i p hp
  refine ⟨hSmooth i t ht p hp, ?_, ?_⟩
  · intro m
    have h := hLip m i t ht 0 (mem_closedBall_self hr.le) p hp
    have hf0 : f i 0 = 0 := frozenTangentHeightChart_zero hsphere v hv (C.index i)
    rw [hf0, iteratedFDeriv_zero, Pi.zero_apply, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hMK m i) (norm_nonneg _))
  · intro t' ht' m
    rw [iteratedFDeriv_sub_apply ((hSmooth i t ht p hp).of_le (by simp))
      ((hSmooth i t' ht' p hp).of_le (by simp))]
    exact (hLip m i t ht t' ht' p hp).trans
      (mul_le_mul_of_nonneg_right (hMK m i) (norm_nonneg _))

set_option cleanup.letToHave false in
/-- On the open charts used by the intersection equations, an arbitrarily
prescribed first-order smallness holds together with uniform spatial jets and
the linear estimate for the difference of any two tangent heights. -/
theorem AnnularChartCover.exists_small_tangentHorizontalHeight_parameter_jet_bounds
    (C : AnnularChartCover A) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hv : v 0 = 0)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ δ > 0, ∃ r > 0, closedBall 0 r ⊆ U ∧
      ∀ t : (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k), t ∈ closedBall 0 r →
      ∀ i : Fin C.count,
        UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
          (tangentHorizontalHeight t.1 (linkDirection (v t.2))) δ ∧
        ∀ p ∈ witnessHorizontalDomain (n := n) C i, ∀ m,
          ‖iteratedFDeriv ℝ m (frozenTangentHeightChart A v (C.index i) t) p‖ ≤ K m ∧
          ∀ t' ∈ closedBall 0 r, ‖iteratedFDeriv ℝ m (frozenTangentHeightChart A v (C.index i) t -
            frozenTangentHeightChart A v (C.index i) t') p‖ ≤ K m * ‖t-t'‖ := by
  obtain ⟨s, hs, hU', K, hK, h⟩ := C.exists_tangentHorizontalHeight_parameter_jet_bounds
    n hsphere hU h0 v hv hΘ
  refine ⟨K, hK, ?_⟩
  intro δ hδ
  let D := K 0 + K 1 + 1
  have hD : 0 < D := by dsimp [D]; linarith only [hK 0, hK 1]
  let r := min s (min 1 (δ/D))
  have hr : 0 < r := lt_min hs (lt_min zero_lt_one (div_pos hδ hD))
  have hrs : r ≤ s := min_le_left ..
  have hr₁ : r ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hrδ : r ≤ δ/D := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,hr,(closedBall_subset_closedBall hrs).trans hU',?_⟩
  intro t ht i
  have hcore {p : ℝ × Vec l × Vec n} (hp : p ∈ witnessHorizontalDomain C i) :
      p ∈ unitAnnulusClosedChartCore C i (1/3) 3 3 :=
    ⟨⟨hp.1.1.le,hp.1.2.le⟩,ball_subset_closedBall hp.2.1,
      closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) (ball_subset_closedBall hp.2.2)⟩
  have H {p : ℝ × Vec l × Vec n} (hp : p ∈ witnessHorizontalDomain C i) :=
    h t (closedBall_subset_closedBall hrs ht) i p (hcore hp)
  have hδt {j : ℕ} (hj : K j ≤ D) : K j * ‖t‖ ≤ δ :=
    (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans
      (by simpa only [mul_comm D _] using
        (le_div_iff₀ hD).mp ((mem_closedBall_zero_iff.mp ht).trans hrδ))
  refine ⟨⟨fun p hp => (H hp).1.contDiffWithinAt, ?_, ?_⟩, ?_⟩
  · intro p hp
    have h₀ := (H hp).2.1 0
    rw [norm_iteratedFDeriv_zero] at h₀
    exact h₀.trans (hδt (j := 0) (by dsimp [D]; linarith only [hK 1]))
  · intro p hp
    have h₁ := (H hp).2.1 1
    rw [norm_iteratedFDeriv_one] at h₁
    exact h₁.trans (hδt (j := 1) (by dsimp [D]; linarith only [hK 0]))
  · intro p hp m
    exact ⟨((H hp).2.1 m).trans (mul_le_of_le_one_right (hK m)
      ((mem_closedBall_zero_iff.mp ht).trans hr₁)),
      fun t' ht' => (H hp).2.2 t' (closedBall_subset_closedBall hrs ht') m⟩

end Schauder.Analyticity
