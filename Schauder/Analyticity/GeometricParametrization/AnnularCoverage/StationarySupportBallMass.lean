import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonRegularPointDensity

/-! # The mass lower bound at every support point -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {N D : ℕ} {M : VarifoldMeasure D}

/-- Every open ball centered on the support contains a regular point,
since the weight is carried by the regular locus. -/
theorem IsMultiplicityOneStationary.exists_regularPoint_mem_ball
    (hM : IsMultiplicityOneStationary N M) {c : Vec D}
    (hc : c ∈ (weight M).support) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ regularSet N (weight M).support, x ∈ ball c r := by
  have hpos := (Measure.mem_support_iff_forall c).mp hc (ball c r) (ball_mem_nhds c hr)
  by_contra hn
  have hempty : ball c r ∩ regularSet N (weight M).support = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    exact hn ⟨x, hx.2, hx.1⟩
  rw [hM.weight_eq_regularArea, Measure.restrict_apply measurableSet_ball, hempty,
    measure_empty] at hpos
  exact (lt_irrefl _ hpos)

/-- The regular locus is dense in the support of a multiplicity-one stationary varifold. -/
theorem IsMultiplicityOneStationary.closure_regularSet_eq_support
    (hM : IsMultiplicityOneStationary N M) :
    closure (regularSet N (weight M).support) = (weight M).support := by
  refine le_antisymm (closure_minimal (fun _ hx => hx.1) (weight M).isClosed_support) ?_
  intro c hc
  apply Metric.mem_closure_iff.2
  intro r hr
  obtain ⟨x, hx, hxc⟩ := hM.exists_regularPoint_mem_ball hc hr
  exact ⟨x, hx, by simpa only [Metric.mem_ball, dist_comm] using hxc⟩

private theorem areaUnitBall_real_pos (N : ℕ) :
    0 < (volume : Measure (Vec N)).real (ball 0 1) := by
  have h : 0 < volume (ball (0 : Vec N) 1) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  exact ENNReal.toReal_pos h.ne' (measure_ball_lt_top (μ := volume)).ne

private theorem areaDensity_one_tendsto_normalizedBallMass {μ : Measure (Vec D)} {c : Vec D}
    (h : HasAreaDensity N μ c 1) :
    Tendsto (fun ρ : ℝ => ρ ^ (-(N : ℤ)) * μ.real (ball c ρ))
      (𝓝[>] 0) (𝓝 ((volume : Measure (Vec N)).real (ball 0 1))) := by
  let V := (volume : Measure (Vec N)).real (ball 0 1)
  have hD : Tendsto (fun ρ : ℝ =>
      (μ (ball c ρ) / (volume (ball (0 : Vec N) 1) * ENNReal.ofReal ρ ^ N)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    have h' := (ENNReal.continuousAt_toReal (x := (1 : ℝ≥0∞)) (by simp)).tendsto.comp h
    simpa only [ENNReal.coe_one, ENNReal.toReal_one, Function.comp_def] using h'
  have hscaled := hD.const_mul V
  rw [mul_one] at hscaled
  refine hscaled.congr' ?_
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hpos] with ρ hρ
  simp only [Measure.real, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ.le, zpow_neg, zpow_natCast]
  change V * ((μ (ball c ρ)).toReal / (V * ρ ^ N)) = (ρ ^ N)⁻¹ * (μ (ball c ρ)).toReal
  have hV : V ≠ 0 := (areaUnitBall_real_pos N).ne'
  field_simp [hV, hρ.ne']

/-- At a regular point, density one and monotonicity bound the mass of
every positive-radius open ball from below. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_ball_of_regular
    (hM : IsMultiplicityOneStationary N M) {c : Vec D}
    (hc : c ∈ regularSet N (weight M).support)
    (hmono : MonotoneOn (fun ρ : ℝ => ρ ^ (-(N : ℤ)) * (weight M).real (ball c ρ)) (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight M).real (ball c r) := by
  have hlim := areaDensity_one_tendsto_normalizedBallMass (hM.hasAreaDensity_one_of_mem_regularSet hc)
  have hnorm : (volume : Measure (Vec N)).real (ball 0 1) ≤
      r ^ (-(N : ℤ)) * (weight M).real (ball c r) := by
    apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < r :=
      nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [hpos, hsmall] with ρ hρ hρr using hmono hρ hr hρr.le
  calc
    _ ≤ (r ^ (-(N : ℤ)) * (weight M).real (ball c r)) * r ^ N :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le _)
    _ = _ := by
      rw [zpow_neg, zpow_natCast]
      field_simp [hr.ne']

/-- The density-one mass bound at regular points extends to every support
point by comparison with regular-centered balls of slightly smaller radius. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_ball_of_mem_support
    (hM : IsMultiplicityOneStationary N M)
    (hmono : ∀ c : Vec D,
      MonotoneOn (fun ρ : ℝ => ρ ^ (-(N : ℤ)) * (weight M).real (ball c ρ)) (Ioi 0))
    {c : Vec D} (hc : c ∈ (weight M).support) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight M).real (ball c r) := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let V := (volume : Measure (Vec N)).real (ball 0 1)
  have hInterior (s : ℝ) (hs : 0 < s) (hsr : s < r) :
      V * s ^ N ≤ (weight M).real (ball c r) := by
    obtain ⟨x, hxReg, hx⟩ := hM.exists_regularPoint_mem_ball hc (sub_pos.mpr hsr)
    have hsub : ball x s ⊆ ball c r := ball_subset_ball' (by
      have hdist : dist x c < r - s := hx
      linarith)
    exact (hM.volumeUnitBall_mul_pow_le_real_ball_of_regular hxReg (hmono x) hs).trans
      (measureReal_mono hsub)
  have hlim : Tendsto (fun s : ℝ => V * s ^ N) (𝓝[<] r) (𝓝 (V * r ^ N)) :=
    (continuous_const.mul (continuous_id.pow N)).continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s := nhdsWithin_le_nhds (Ioi_mem_nhds hr)
  have hlt : ∀ᶠ s : ℝ in 𝓝[<] r, s < r := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with s hs hsr using hInterior s hs hsr

end Schauder.Analyticity
