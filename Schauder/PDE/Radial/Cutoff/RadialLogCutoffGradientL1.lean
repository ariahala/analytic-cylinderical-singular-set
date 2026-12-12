import Schauder.PDE.Radial.Cutoff.RadialLogCutoff
import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem logGradient_coordinate_le_norm {j : ℕ} (x : Vec j) (i : Fin j) :
    ‖x i‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ i)

private theorem logGradient_coordinates_preserveVolume (j : ℕ) :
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

private theorem logGradient_split_preservesVolume (j : ℕ) :
    MeasurePreserving (fun x : Fin (j + 1) → ℝ =>
      (x 0, fun i : Fin j => x i.succ)) volume volume := by
  convert volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0 using 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove] <;> rfl

open Real intervalIntegral in
private theorem logGradient_integrable_inv_radius (k n : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun p : Vec k × Vec n => ‖p.1‖⁻¹)
      (Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  let D := Metric.ball (0 : Vec (j + 1 + 1)) 1 ×ˢ Metric.ball (0 : Vec n) 1
  let U := Fin j → ℝ
  let V := Fin n → ℝ
  let X := (ℝ × (ℝ × U)) × V
  let T : Vec (j + 1 + 1) × Vec n → X :=
    fun p => ((p.1 0, (p.1 (Fin.succ 0), fun i => p.1 i.succ.succ)), fun i => p.2 i)
  have hsplit : MeasurePreserving
      (fun q : ℝ × (Fin (j + 1) → ℝ) => (q.1, (q.2 0, fun i : Fin j => q.2 i.succ)))
      volume volume := by
    have hid : MeasurePreserving (id : ℝ → ℝ) volume volume := ⟨measurable_id, Measure.map_id⟩
    first
    | exact hid.prod (logGradient_split_preservesVolume j)
    | exact hid.prod_map (logGradient_split_preservesVolume j)
  have hT : MeasurePreserving T volume volume := by
    have hleft := hsplit.comp ((logGradient_split_preservesVolume (j + 1)).comp
      (logGradient_coordinates_preserveVolume (j + 1 + 1)))
    first
    | exact hleft.prod (logGradient_coordinates_preserveVolume n)
    | exact hleft.prod_map (logGradient_coordinates_preserveVolume n)
  let β : ℝ := -(1 / 2)
  let f : ℝ → ℝ := (Ioo 0 1).indicator (fun t => t ^ β)
  have hf : Integrable f := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ β) volume 0 1 :=
      intervalIntegrable_rpow' (by norm_num [β])
    exact (integrable_indicator_iff measurableSet_Ioo).2
      (hi.1.mono_set (fun _ ht => ⟨ht.1, ht.2.le⟩))
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    first
    | exact measurePreserving_neg (volume : Measure ℝ)
    | exact Measure.measurePreserving_neg (volume : Measure ℝ)
    | exact (LinearIsometryEquiv.neg ℝ ℝ).measurePreserving
  let w : ℝ → ℝ := fun t => f t + f (-t)
  have hw : Integrable w := by
    have hf' : Integrable f (Measure.map (fun t : ℝ => -t) volume) := hneg.map_eq.symm ▸ hf
    exact hf.add ((integrable_map_measure hf'.aestronglyMeasurable
      hneg.measurable.aemeasurable).mp hf')
  have hw_eq (t : ℝ) (ht : t ≠ 0) (ht' : |t| < 1) : w t = |t| ^ β := by
    rcases lt_or_gt_of_ne ht with hn | hp
    · have hmem : -t ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hn, (abs_lt.mp ht').1 |> neg_lt.mp⟩
      have hout : t ∉ Ioo (0 : ℝ) 1 := fun h => hn.not_gt h.1
      simp only [w, f, indicator_of_mem hmem, indicator_of_notMem hout, zero_add, abs_of_neg hn]
    · have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨hp, (abs_lt.mp ht').2⟩
      have hout : -t ∉ Ioo (0 : ℝ) 1 := fun h => (neg_nonpos.mpr hp.le).not_gt h.1
      simp only [w, f, indicator_of_mem hmem, indicator_of_notMem hout, add_zero, abs_of_pos hp]
  let A (l : ℕ) := (Metric.closedBall (0 : Fin l → ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hA (l : ℕ) : Integrable (A l) := by
    let B := Metric.closedBall (0 : Fin l → ℝ) 1
    have hB : IsCompact B := isCompact_closedBall _ _
    letI : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simpa using hB.measure_lt_top⟩
    exact (integrable_indicator_iff hB.measurableSet).2 (integrable_const 1)
  have hbox {l : ℕ} (x : Fin l → ℝ) (hx : ∀ i, ‖x i‖ ≤ 1) :
      x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    first
    | exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 hx
    | exact (pi_norm_le_iff (by norm_num)).2 hx
    | exact pi_norm_le_iff_of_nonneg.mpr hx
    | exact pi_norm_le_iff.2 hx
  let b : X → ℝ := fun q => (w q.1.1 * (w q.1.2.1 * A j q.1.2.2)) * A n q.2
  have hinner : Integrable (fun q : ℝ × U => w q.1 * A j q.2) := by
    first
    | exact hw.prod_mul (hA j)
    | exact hw.mul_prod (hA j)
  have houter : Integrable (fun q : ℝ × (ℝ × U) => w q.1 * (w q.2.1 * A j q.2.2)) := by
    first
    | exact hw.prod_mul hinner
    | exact hw.mul_prod hinner
  have hb : Integrable b := by
    first
    | exact houter.prod_mul (hA n)
    | exact houter.mul_prod (hA n)
  have hzero₁ : ∀ᵐ q : X ∂volume, q.1.1 ≠ 0 := by
    rw [ae_iff]
    have he : {q : X | ¬ q.1.1 ≠ 0} =
        (({0} : Set ℝ) ×ˢ (univ : Set (ℝ × U))) ×ˢ (univ : Set V) := by
      apply Set.ext
      rintro ⟨⟨t, u⟩, v⟩
      change (¬ t ≠ 0) ↔ (t ∈ ({0} : Set ℝ) ∧ u ∈ univ) ∧ v ∈ univ
      simp only [not_not, mem_singleton_iff, mem_univ, and_true]
    rw [he]
    change ((volume.prod volume).prod volume)
      ((({0} : Set ℝ) ×ˢ (univ : Set (ℝ × U))) ×ˢ (univ : Set V)) = 0
    simp only [Measure.prod_prod, measure_singleton, zero_mul]
  have hzero₂ : ∀ᵐ q : X ∂volume, q.1.2.1 ≠ 0 := by
    rw [ae_iff]
    have he : {q : X | ¬ q.1.2.1 ≠ 0} =
        ((univ : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set U))) ×ˢ (univ : Set V) := by
      apply Set.ext
      rintro ⟨⟨s, t, u⟩, v⟩
      change (¬ t ≠ 0) ↔ (s ∈ univ ∧ t ∈ ({0} : Set ℝ) ∧ u ∈ univ) ∧ v ∈ univ
      simp only [not_not, mem_singleton_iff, mem_univ, true_and, and_true]
    rw [he]
    change ((volume.prod (volume.prod volume)).prod volume)
      (((univ : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set U))) ×ˢ (univ : Set V)) = 0
    simp only [Measure.prod_prod, measure_singleton, zero_mul, mul_zero]
  have hb' : Integrable b (Measure.map T volume) := hT.map_eq.symm ▸ hb
  have hbD : IntegrableOn (b ∘ T) D :=
    ((integrable_map_measure hb'.aestronglyMeasurable hT.measurable.aemeasurable).mp
      hb').integrableOn
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  apply hbD.mono' (continuous_fst.norm.measurable.inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_of_ae (hT.quasiMeasurePreserving.ae hzero₁),
    ae_restrict_of_ae (hT.quasiMeasurePreserving.ae hzero₂), ae_restrict_mem hD] with p hp₀ hp₁ hp
  change p.1 0 ≠ 0 at hp₀
  change p.1 (Fin.succ 0) ≠ 0 at hp₁
  have hx : ‖p.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.1
  have hy : ‖p.2‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  have hc₀ : |p.1 0| ≤ ‖p.1‖ := logGradient_coordinate_le_norm p.1 0
  have hc₁ : |p.1 (Fin.succ 0)| ≤ ‖p.1‖ :=
    logGradient_coordinate_le_norm p.1 (Fin.succ 0)
  have hr : 0 < ‖p.1‖ := (abs_pos.mpr hp₀).trans_le hc₀
  have hβ : β ≤ 0 := by norm_num [β]
  have htail := hbox (fun i : Fin j => p.1 i.succ.succ)
    (fun i => (logGradient_coordinate_le_norm p.1 i.succ.succ).trans hx.le)
  have htang := hbox (fun i : Fin n => p.2 i)
    (fun i => (logGradient_coordinate_le_norm p.2 i).trans hy.le)
  change ‖‖p.1‖⁻¹‖ ≤ (w (p.1 0) * (w (p.1 (Fin.succ 0)) *
    A j (fun i => p.1 i.succ.succ))) * A n (fun i => p.2 i)
  simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), A,
    indicator_of_mem htail, indicator_of_mem htang, mul_one,
    hw_eq _ hp₀ (hc₀.trans_lt hx), hw_eq _ hp₁ (hc₁.trans_lt hx)]
  calc
    ‖p.1‖⁻¹ = ‖p.1‖ ^ β * ‖p.1‖ ^ β := by
      rw [← Real.rpow_add hr, show β + β = -1 by norm_num [β], Real.rpow_neg_one]
    _ ≤ |p.1 0| ^ β * |p.1 (Fin.succ 0)| ^ β :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hp₀) hc₀ hβ)
        (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hp₁) hc₁ hβ)
        (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem logGradient_profile_contDiff :
    ContDiff ℝ 2 Real.smoothTransition := by
  first
  | exact Real.smoothTransition.contDiff
  | exact (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).of_le
      (by decide)

private theorem logGradient_profile_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hs := logGradient_profile_contDiff
  have hd : ContDiff ℝ 1 (deriv Real.smoothTransition) := by
    first
    | exact hs.deriv' (by norm_num)
    | exact hs.deriv (by norm_num)
    | exact hs.deriv'
    | exact hs.deriv
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hd.continuous.norm.continuousOn
  refine ⟨‖deriv Real.smoothTransition t₀‖, norm_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hmax ht
  have hzero : deriv Real.smoothTransition t = 0 := by
    by_cases hlt : t < 0
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact Real.smoothTransition.zero_of_nonpos (show z < 0 from hz).le
    · have hgt : 1 < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt hlt, h⟩)
      apply HasDerivAt.deriv
      apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact Real.smoothTransition.one_of_one_le (show 1 < z from hz).le
  rw [hzero, norm_zero]
  exact norm_nonneg _

/-- The operator norm of the logarithmic axis cutoff derivative has an `L¹`
bound uniform in the logarithmic width, with rate `1 / L`. -/
theorem integrableOn_and_integral_norm_le_radialLogCutoff_gradient
    (k n : ℕ) (hk : 2 ≤ k) (_hn : 1 ≤ n) :
    let D := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      IntegrableOn (fun p : Vec k × Vec n =>
        ‖fderiv ℝ (fun x : Vec k => radialLogCutoff L ‖x‖) p.1‖) D ∧
      (∫ p in D, ‖fderiv ℝ (fun x : Vec k => radialLogCutoff L ‖x‖) p.1‖) ≤ C / L := by
  intro D
  have hi : IntegrableOn (fun p : Vec k × Vec n => ‖p.1‖⁻¹) D :=
    logGradient_integrable_inv_radius k n hk
  obtain ⟨M, hM, hprofile⟩ := logGradient_profile_bound
  have hI : 0 ≤ ∫ p : Vec k × Vec n in D, ‖p.1‖⁻¹ :=
    integral_nonneg (fun p => inv_nonneg.mpr (norm_nonneg p.1))
  refine ⟨M * (∫ p : Vec k × Vec n in D, ‖p.1‖⁻¹), mul_nonneg hM hI, ?_⟩
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨hsmooth, hvanish, _, _⟩ := radialLogCutoff_properties L hLpos
  let χ : Vec k → ℝ := fun x => radialLogCutoff L ‖x‖
  have haxis : χ =ᶠ[𝓝 (0 : Vec k)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Vec k) (Real.exp_pos (-2 * L))] with x hx
    exact hvanish ‖x‖ (by
      have hx' := Metric.mem_ball.mp hx
      rw [dist_zero_right] at hx'
      exact hx'.le)
  have hnorm (x : Vec k) (hx : x ≠ 0) : ContDiffAt ℝ 1 (fun z : Vec k => ‖z‖) x := by
    first
    | exact contDiffAt_norm hx
    | exact contDiffAt_norm ℝ hx
    | exact contDiffAt_norm (norm_pos_iff.mpr hx)
  have hcut : ContDiff ℝ 1 (radialLogCutoff L) := hsmooth.of_le (by decide)
  have hχ : ContDiff ℝ 1 χ := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x = 0
    · subst x
      have hc : ContDiffAt ℝ 1 (fun _ : Vec k => (0 : ℝ)) 0 := contDiffAt_const
      exact hc.congr_of_eventuallyEq haxis
    · exact hcut.contDiffAt.comp x (hnorm x hx)
  have hpoint (x : Vec k) : ‖fderiv ℝ χ x‖ ≤ (M / L) * ‖x‖⁻¹ := by
    by_cases hx : x = 0
    · subst x
      have hc : HasFDerivAt (fun _ : Vec k => (0 : ℝ)) (0 : Vec k →L[ℝ] ℝ) 0 := by
        first
        | exact hasFDerivAt_const (0 : Vec k) (0 : ℝ)
        | exact hasFDerivAt_const (0 : ℝ) (0 : Vec k)
      have hd : HasFDerivAt χ (0 : Vec k →L[ℝ] ℝ) 0 := by
        first
        | exact hc.congr_of_eventuallyEq haxis
        | exact hc.congr_of_eventuallyEq haxis.symm
      rw [hd.fderiv]
      simp only [norm_zero, inv_zero, mul_zero, le_refl]
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let η : ℝ → ℝ := fun s => Real.smoothTransition (2 + Real.log s / L)
      have he : radialLogCutoff L =ᶠ[𝓝 ‖x‖] η := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact if_pos (show 0 < s from hs)
      have hη :
          deriv η ‖x‖ = deriv Real.smoothTransition (2 + Real.log ‖x‖ / L) / (L * ‖x‖) :=
        (radialLogCutoff_translation_derivatives k Real.smoothTransition
          logGradient_profile_contDiff L ‖x‖ hLpos hr).1
      have hderiv :
          deriv (radialLogCutoff L) ‖x‖ =
            deriv Real.smoothTransition (2 + Real.log ‖x‖ / L) / (L * ‖x‖) := by
        rw [he.deriv_eq, hη]
      have hscalar : ‖fderiv ℝ (radialLogCutoff L) ‖x‖‖ ≤ (M / L) * ‖x‖⁻¹ := by
        have hnorm_eq : ‖fderiv ℝ (radialLogCutoff L) ‖x‖‖ =
            ‖deriv (radialLogCutoff L) ‖x‖‖ := by
          first
          | exact norm_fderiv_eq_norm_deriv
          | exact norm_deriv_eq_norm_fderiv.symm
          | rw [← norm_deriv_eq_norm_fderiv]
          | rw [norm_fderiv_eq_norm_deriv]
        rw [hnorm_eq, hderiv, norm_div, Real.norm_of_nonneg (mul_nonneg hLpos.le hr.le)]
        calc
          ‖deriv Real.smoothTransition (2 + Real.log ‖x‖ / L)‖ / (L * ‖x‖)
              ≤ M / (L * ‖x‖) := div_le_div_of_nonneg_right (hprofile _) (mul_nonneg hLpos.le hr.le)
          _ = (M / L) * ‖x‖⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv (M / L)]
      have hlip : LipschitzWith 1 (fun z : Vec k => ‖z‖) := by
        apply LipschitzWith.of_dist_le_mul
        intro a b
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm,
          ← Real.norm_eq_abs] using (abs_norm_sub_norm_le a b)
      have hop : ‖fderiv ℝ (fun z : Vec k => ‖z‖) x‖ ≤ 1 := by
        simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip)
      have hcomp : fderiv ℝ χ x =
          (fderiv ℝ (radialLogCutoff L) ‖x‖).comp (fderiv ℝ (fun z : Vec k => ‖z‖) x) := by
        have hout : DifferentiableAt ℝ (radialLogCutoff L) ‖x‖ :=
          (hcut.differentiable one_ne_zero) ‖x‖
        exact (hout.hasFDerivAt.comp x ((hnorm x hx).differentiableAt
          (by norm_num)).hasFDerivAt).fderiv
      rw [hcomp]
      calc
        ‖(fderiv ℝ (radialLogCutoff L) ‖x‖).comp (fderiv ℝ (fun z : Vec k => ‖z‖) x)‖
            ≤ ‖fderiv ℝ (radialLogCutoff L) ‖x‖‖ * ‖fderiv ℝ (fun z : Vec k => ‖z‖) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (radialLogCutoff L) ‖x‖‖ := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hop (norm_nonneg (fderiv ℝ (radialLogCutoff L) ‖x‖)))
        _ ≤ (M / L) * ‖x‖⁻¹ := hscalar
  have hgrad : Continuous (fun p : Vec k × Vec n => ‖fderiv ℝ χ p.1‖) :=
    (hχ.continuous_fderiv (by norm_num)).norm.comp continuous_fst
  have hmajor : IntegrableOn (fun p : Vec k × Vec n => (M / L) * ‖p.1‖⁻¹) D :=
    hi.const_mul _
  have hfi : IntegrableOn (fun p : Vec k × Vec n => ‖fderiv ℝ χ p.1‖) D :=
    hmajor.mono' hgrad.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint p.1)
  refine ⟨hfi, ?_⟩
  calc
    (∫ p in D, ‖fderiv ℝ χ p.1‖)
        ≤ ∫ p : Vec k × Vec n in D, (M / L) * ‖p.1‖⁻¹ :=
      integral_mono hfi hmajor (fun p => hpoint p.1)
    _ = (M * (∫ p : Vec k × Vec n in D, ‖p.1‖⁻¹)) / L := by
      rw [integral_const_mul]
      ring

end Schauder
