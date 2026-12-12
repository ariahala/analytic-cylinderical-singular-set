import Schauder.Basic
import Schauder.PDE.Radial.Flux.RadialFluxCoordinateDivergence

namespace Schauder

open MeasureTheory Filter
open scoped NNReal

private theorem radialLift_coordinate_le_norm {j : ℕ} (x : Vec j) (i : Fin j) :
    ‖x i‖ ≤ ‖x‖ := by
  first
  | exact PiLp.norm_apply_le x i
  | exact PiLp.norm_apply_le (by norm_num) x i
  | rw [EuclideanSpace.norm_eq]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

private theorem radialLift_coordinates_preserveVolume (j : ℕ) :
    MeasurePreserving (fun x : Vec j => fun i => x i) volume volume := by
  first
  | exact EuclideanSpace.volume_preserving_equiv _
  | exact EuclideanSpace.volume_preserving_equiv
  | exact EuclideanSpace.volume_preserving_measurableEquiv _
  | exact EuclideanSpace.volume_preserving_measurableEquiv
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
  | exact PiLp.volume_preserving_ofLp _
  | exact PiLp.volume_preserving_ofLp
  | exact (EuclideanSpace.basisFun (Fin j) ℝ).measurePreserving_repr

private theorem radialLift_split_preservesVolume (j : ℕ) :
    MeasurePreserving (fun x : Fin (j + 1) → ℝ =>
      (x 0, fun i : Fin j => x i.succ)) volume volume := by
  have h : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
  convert h using 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove] <;> rfl

open Real intervalIntegral in
private theorem radialLift_integrable_positivePower (β R : ℝ) (hβ : -1 < β)
    (hR : 0 < R) :
    Integrable ((Set.Ioo 0 R).indicator (fun t : ℝ => t ^ β)) := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ β) volume 0 R :=
    intervalIntegrable_rpow' hβ
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact h.1.mono_set (fun _ ht => ⟨ht.1, ht.2.le⟩)

private theorem radialLift_integrable_boxIndicator (j : ℕ) (R : ℝ) :
    Integrable ((Metric.closedBall (0 : Fin j → ℝ) R).indicator
      (fun _ => (1 : ℝ))) := by
  let B := Metric.closedBall (0 : Fin j → ℝ) R
  have hB : IsCompact B := isCompact_closedBall _ _
  letI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simpa using hB.measure_lt_top⟩
  exact (integrable_indicator_iff hB.measurableSet).2 (integrable_const 1)

private theorem radialLift_mem_coordinateBox {j : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (v : Fin j → ℝ) (hv : ∀ i, ‖v i‖ ≤ R) :
    v ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  first
  | exact (pi_norm_le_iff_of_nonneg hR).2 hv
  | exact (pi_norm_le_iff hR).2 hv
  | exact pi_norm_le_iff_of_nonneg.mpr hv
  | exact (pi_norm_le_iff_of_nonempty).2 hv
  | exact pi_norm_le_iff.2 hv

private theorem radialLift_integrable_comp
    {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] {T : X → Y} {f : Y → ℝ}
    (hT : MeasurePreserving T volume volume) (hf : Integrable f) :
    Integrable (f ∘ T) := by
  have hf' : Integrable f (Measure.map T volume) := hT.map_eq.symm ▸ hf
  exact (integrable_map_measure hf'.aestronglyMeasurable hT.measurable.aemeasurable).mp hf'

/-- Hölder decay in the radial variables makes division by their radius locally
integrable across the axis. Only one radial coordinate is needed for the majorant. -/
theorem integrableOn_radialLift_div_radius
    (k n d : ℕ) (hk : 1 ≤ k) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (R : ℝ) (hR : 0 < R) (M : ℝ≥0) (G : Vec k × Vec n → Vec d)
    (hG : AEStronglyMeasurable G
      (volume.restrict (Metric.ball (0 : Vec k) R ×ˢ Metric.ball (0 : Vec n) R)))
    (hbound : ∀ p ∈ Metric.ball (0 : Vec k) R ×ˢ Metric.ball (0 : Vec n) R,
      p.1 ≠ 0 → ‖G p‖ ≤ (M : ℝ) * ‖p.1‖ ^ (α : ℝ)) :
    IntegrableOn (fun p : Vec k × Vec n => ‖p.1‖⁻¹ • G p)
      (Metric.ball (0 : Vec k) R ×ˢ Metric.ball (0 : Vec n) R) := by
  cases k with
  | zero => omega
  | succ j =>
    let D := Metric.ball (0 : Vec (j + 1)) R ×ˢ Metric.ball (0 : Vec n) R
    let X := (ℝ × (Fin j → ℝ)) × (Fin n → ℝ)
    let T : Vec (j + 1) × Vec n → X :=
      fun p => ((p.1 0, fun i => p.1 i.succ), fun i => p.2 i)
    have hm : MeasurePreserving T volume volume := by
      have hr := (radialLift_split_preservesVolume j).comp
        (radialLift_coordinates_preserveVolume (j + 1))
      have ht := radialLift_coordinates_preserveVolume n
      first
      | exact hr.prod ht
      | exact hr.prod_map ht
    let β : ℝ := (α : ℝ) - 1
    have hαpos : (0 : ℝ) < α := by exact_mod_cast hα₀
    have hαlt : (α : ℝ) < 1 := by exact_mod_cast hα₁
    have hβ₀ : -1 < β := by dsimp [β]; linarith
    have hβ₁ : β ≤ 0 := by dsimp [β]; linarith
    let f : ℝ → ℝ := (Set.Ioo 0 R).indicator (fun t : ℝ => t ^ β)
    have hf : Integrable f := radialLift_integrable_positivePower β R hβ₀ hR
    have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := by
      first
      | exact measurePreserving_neg (volume : Measure ℝ)
      | exact Measure.measurePreserving_neg (volume : Measure ℝ)
      | exact (LinearIsometryEquiv.neg ℝ ℝ).measurePreserving
    let w : ℝ → ℝ := fun t => (M : ℝ) * (f t + f (-t))
    have hw : Integrable w :=
      (hf.add (radialLift_integrable_comp hneg hf)).const_mul _
    have hw_eq (t : ℝ) (ht : t ≠ 0) (htR : |t| < R) :
        w t = (M : ℝ) * |t| ^ β := by
      obtain htR' := abs_lt.mp htR
      rcases lt_or_gt_of_ne ht with htneg | htpos
      · have hnot : t ∉ Set.Ioo (0 : ℝ) R := fun h => htneg.not_gt h.1
        have hmem : -t ∈ Set.Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
        simp only [w, f, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem,
          zero_add, abs_of_neg htneg]
      · have hmem : t ∈ Set.Ioo (0 : ℝ) R := ⟨htpos, htR'.2⟩
        have hnot : -t ∉ Set.Ioo (0 : ℝ) R := fun h => by linarith [h.1]
        simp only [w, f, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot,
          add_zero, abs_of_pos htpos]
    let A (l : ℕ) := (Metric.closedBall (0 : Fin l → ℝ) R).indicator
      (fun _ => (1 : ℝ))
    let b : X → ℝ := fun q => (w q.1.1 * A j q.1.2) * A n q.2
    have hleft : Integrable (fun q : ℝ × (Fin j → ℝ) => w q.1 * A j q.2) := by
      have hA : Integrable (A j) := radialLift_integrable_boxIndicator j R
      first
      | exact hw.prod_mul hA
      | exact hw.mul_prod hA
    have hb : Integrable b := by
      have hA : Integrable (A n) := radialLift_integrable_boxIndicator n R
      first
      | exact hleft.prod_mul hA
      | exact hleft.mul_prod hA
    have hnull : ∀ᵐ q : X ∂volume, q.1.1 ≠ 0 := by
      rw [ae_iff]
      have hs : {q : X | ¬ q.1.1 ≠ 0} =
          (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin j → ℝ))) ×ˢ
            (Set.univ : Set (Fin n → ℝ)) := by
        apply Set.ext
        rintro ⟨⟨t, x⟩, y⟩
        change (¬ t ≠ 0) ↔
          (t ∈ ({0} : Set ℝ) ∧ x ∈ Set.univ) ∧ y ∈ Set.univ
        simp only [not_not, Set.mem_singleton_iff, Set.mem_univ, and_true]
      rw [hs]
      change ((volume.prod volume).prod volume)
        ((({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin j → ℝ))) ×ˢ
          (Set.univ : Set (Fin n → ℝ))) = 0
      simp only [Measure.prod_prod, measure_singleton, zero_mul]
    have hn : ∀ᵐ p : Vec (j + 1) × Vec n ∂volume.restrict D, p.1 0 ≠ 0 :=
      ae_restrict_of_ae (hm.quasiMeasurePreserving.ae hnull)
    have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet
    have hsm : AEStronglyMeasurable
        (fun p : Vec (j + 1) × Vec n => ‖p.1‖⁻¹ • G p) (volume.restrict D) :=
      (continuous_fst.norm.measurable.inv.aestronglyMeasurable).smul hG
    have hbD : IntegrableOn (b ∘ T) D := (radialLift_integrable_comp hm hb).integrableOn
    apply hbD.mono' hsm
    filter_upwards [hn, ae_restrict_mem hD] with p ht hp
    have hp₁ : ‖p.1‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hp.1
    have hp₂ : ‖p.2‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hp.2
    have haxis : p.1 ≠ 0 := by
      intro e
      apply ht
      simp [e]
    have hrad : 0 < ‖p.1‖ := norm_pos_iff.mpr haxis
    have hcoord : |p.1 0| ≤ ‖p.1‖ := by
      simpa only [Real.norm_eq_abs] using radialLift_coordinate_le_norm p.1 0
    have hj : (fun i : Fin j => p.1 i.succ) ∈ Metric.closedBall 0 R :=
      radialLift_mem_coordinateBox hR.le _ fun i =>
        (radialLift_coordinate_le_norm p.1 i.succ).trans hp₁.le
    have hy : (fun i : Fin n => p.2 i) ∈ Metric.closedBall 0 R :=
      radialLift_mem_coordinateBox hR.le _ fun i =>
        (radialLift_coordinate_le_norm p.2 i).trans hp₂.le
    change ‖‖p.1‖⁻¹ • G p‖ ≤ (w (p.1 0) * A j (fun i => p.1 i.succ)) *
      A n (fun i => p.2 i)
    simp only [A, Set.indicator_of_mem hj, Set.indicator_of_mem hy, mul_one,
      hw_eq _ ht (hcoord.trans_lt hp₁)]
    calc
      ‖‖p.1‖⁻¹ • G p‖ = ‖p.1‖⁻¹ * ‖G p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hrad.le)]
      _ ≤ ‖p.1‖⁻¹ * ((M : ℝ) * ‖p.1‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound p hp haxis) (inv_nonneg.mpr hrad.le)
      _ = (M : ℝ) * ‖p.1‖ ^ β := by
        dsimp only [β]
        rw [sub_eq_add_neg, Real.rpow_add hrad, Real.rpow_neg hrad.le, Real.rpow_one]
        ring
      _ ≤ (M : ℝ) * |p.1 0| ^ β :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) hcoord hβ₁) M.coe_nonneg

end Schauder
