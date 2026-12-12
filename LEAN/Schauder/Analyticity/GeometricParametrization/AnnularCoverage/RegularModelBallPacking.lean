import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Schauder.Analyticity.Foundations.ModelCone.Varifold

/-! # Finite disjoint balls on a set of density-one points -/

namespace Schauder.Analyticity

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

variable {D N : ℕ} {μ : Measure (Vec D)} [IsLocallyFiniteMeasure μ]

private theorem exists_small_closedBall_of_areaDensity_one {x : Vec D}
    (hDensity : HasAreaDensity N μ x 1) {O : Set (Vec D)} (hO : IsOpen O) (hx : x ∈ O)
    {L : ℝ} (hL : 1 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) δ, closedBall x r ⊆ O ∧
      μ (closedBall x r) ≤ ENNReal.ofReal L *
        (volume (ball (0 : Vec N) 1) * ENNReal.ofReal r ^ N) := by
  let V := volume (ball (0 : Vec N) 1)
  have hV : 0 < V := isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hVFinite : V ≠ ∞ := (measure_ball_lt_top (μ := volume)).ne
  have hLPos : 0 < L := zero_lt_one.trans hL
  have hL' : (1 : ℝ≥0∞) < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hLPos).2 hL
  have hLimit : Tendsto (fun r : ℝ => μ (ball x r) / (V * ENNReal.ofReal r ^ N))
      (𝓝[>] 0) (𝓝 1) := by simpa only [HasAreaDensity, ENNReal.coe_one, V] using hDensity
  obtain ⟨a, ha, hUpper⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hLimit.eventually_lt_const hL')
  obtain ⟨b, hb, hBall⟩ := Metric.isOpen_iff.mp hO x hx
  let c := min δ (min a b)
  have hc : 0 < c := lt_min hδ (lt_min ha hb)
  have hCount : {r : ℝ | 0 < μ (sphere x r)}.Countable :=
    Measure.countable_meas_level_set_pos (μ := μ) (g := fun y : Vec D => dist y x)
      (continuous_id.dist continuous_const).measurable
  obtain ⟨r, hr, hNull⟩ : ∃ r ∈ Ioo (0 : ℝ) c, ¬ 0 < μ (sphere x r) := by
    by_contra! h
    exact (not_le_of_gt hc) (Cardinal.Real.Ioo_countable_iff.mp (hCount.mono fun r hr => h r hr))
  have hZero : μ (sphere x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hNull)
  have hEq : μ (closedBall x r) = μ (ball x r) := by
    apply le_antisymm ?_ (measure_mono ball_subset_closedBall)
    rw [← ball_union_sphere]
    exact (measure_union_le _ _).trans_eq (by rw [hZero, add_zero])
  have hR : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr.1
  have hDen : V * ENNReal.ofReal r ^ N ≠ 0 := mul_ne_zero hV.ne' (pow_ne_zero _ hR.ne')
  have hDenFinite : V * ENNReal.ofReal r ^ N ≠ ∞ :=
    ENNReal.mul_ne_top hVFinite (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hUB := hUpper ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩,
    (closedBall_subset_ball (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans hBall, ?_⟩
  rw [hEq]
  exact ((ENNReal.div_lt_iff (.inl hDen) (.inl hDenFinite)).mp hUB).le

/-- Finite disjoint closed balls at density-one centers account for the mass
of a finite-mass set up to any positive tolerance. The prescribed positive
radius bounds allow the balls to stay in smaller neighborhoods of their centers. -/
theorem exists_finset_disjoint_closedBall_packing_of_areaDensity_one
    {E O : Set (Vec D)} (hFinite : μ E ≠ ∞) (hO : IsOpen O) (hEO : E ⊆ O)
    (hDensity : ∀ x ∈ E, HasAreaDensity N μ x 1)
    (R : Vec D → ℝ) (hR : ∀ x ∈ E, 0 < R x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Vec D)) (r : Vec D → ℝ),
      (∀ x ∈ s, x ∈ E ∧ r x ∈ Ioo (0 : ℝ) (R x) ∧ closedBall x (r x) ⊆ O) ∧
      (↑s : Set (Vec D)).PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      μ.real E - ε ≤ ∑ x ∈ s, (volume : Measure (Vec N)).real (ball 0 1) * (r x) ^ N := by
  classical
  by_cases hSmall : μ.real E - ε ≤ 0
  · exact ⟨∅, fun _ => 0, by simp, by simp, by simpa using hSmall⟩
  have hTarget : 0 < μ.real E - ε := lt_of_not_ge hSmall
  let V := volume (ball (0 : Vec N) 1)
  let q := μ.real E - ε / 2
  let L := q / (μ.real E - ε)
  have hL : 1 < L := (lt_div_iff₀ hTarget).2 (by dsimp only [q]; linarith)
  have hLPos : 0 < L := zero_lt_one.trans hL
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  let f (x : Vec D) := {r : ℝ | closedBall x r ⊆ O ∧
    μ (closedBall x r) ≤ ENNReal.ofReal L * (V * ENNReal.ofReal r ^ N)}
  have hFine (x : Vec D) (hx : x ∈ E) (δ : ℝ) (hδ : 0 < δ) : (f x ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨r, hr, hSub, hMass⟩ := exists_small_closedBall_of_areaDensity_one
      (hDensity x hx) hO (hEO hx) hL hδ
    exact ⟨r, ⟨hSub, hMass⟩, hr⟩
  obtain ⟨t, r, hCount, htE, hr, hNull, hDisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f E hFine R hR
  let _ : Countable t := hCount.to_subtype
  let B (i : t) := closedBall i.val (r i.val)
  have hMeasure : μ E ≤ ∑' i, μ (B i) := by
    have hCover : μ E ≤ μ (⋃ i, B i) := by
      have hDiff : μ (E \ ⋃ i, B i) = 0 := by
        simpa only [B, biUnion_eq_iUnion] using hNull
      simpa only [zero_add] using (tsub_le_iff_right.mp (le_measure_sdiff.trans_eq hDiff))
    exact hCover.trans (measure_iUnion_le B)
  have hLt : ENNReal.ofReal q < μ E := by
    rw [← ENNReal.ofReal_toReal hFinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < μ.real E)).2
      (by dsimp only [q]; linarith)
  rw [tsum_eq_iSup_sum] at hMeasure
  obtain ⟨J, hJ⟩ := lt_iSup_iff.mp (hLt.trans_le hMeasure)
  have hVFinite : V ≠ ∞ := (measure_ball_lt_top (μ := volume)).ne
  have hUpper (i : t) : μ (B i) ≤ ENNReal.ofReal (L * (V.toReal * (r i.val) ^ N)) := by
    refine ((hr i.val i.property).1.2).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hVFinite, ← ENNReal.ofReal_pow (hr i.val i.property).2.1.le,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hLPos.le,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hSum := hJ.trans_le (Finset.sum_le_sum fun i _ => hUpper i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg hLPos.le (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hr i.val i.property).2.1.le _))),
    ← Finset.mul_sum] at hSum
  have hReal : q < L * ∑ i ∈ J, V.toReal * (r i.val) ^ N :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq).1 hSum
  have hScale : L * (μ.real E - ε) = q := div_mul_cancel₀ _ hTarget.ne'
  have hFinal : μ.real E - ε ≤ ∑ i ∈ J, V.toReal * (r i.val) ^ N :=
    (lt_of_mul_lt_mul_left (hScale.trans_lt hReal) hLPos.le).le
  let e : t ↪ Vec D := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨J.map e, r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨htE i.property, (hr i.val i.property).2, (hr i.val i.property).1.1⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact hDisj i.property j.property hxy
  · simpa only [Finset.sum_map, e, Function.Embedding.coeFn_mk, V, Measure.real] using hFinal

end Schauder.Analyticity
