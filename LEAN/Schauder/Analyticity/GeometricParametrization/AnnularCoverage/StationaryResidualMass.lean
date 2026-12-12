import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryLocalBallMassMonotonicity
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportBallMass
import Mathlib.MeasureTheory.Measure.Sub

/-! # Local first variation and mass of a positive stationary residual -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

open private areaDensity_one_tendsto_normalizedBallMass from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportBallMass

variable {D N : ℕ} {M G V : VarifoldMeasure D} {Ω : Set (Vec D)}

/-- Restricting the spatial positions preserves stationarity inside the
restriction region, because the test derivative vanishes outside it. -/
theorem StationaryOn.restrict_fst (hM : StationaryOn M Ω) (U : Set (Vec D)) :
    StationaryOn (M.restrict (Prod.fst ⁻¹' U)) (Ω ∩ U) := by
  intro X hX hc hs
  let f (z : Vec D × PlaneMatrix D) :=
    LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
  have hf : Integrable f M ∧ (∫ z, f z ∂M) = 0 := hM X hX hc (fun _ hx => (hs hx).1)
  refine ⟨hf.1.mono_measure Measure.restrict_le_self, ?_⟩
  have he : (∫ z in Prod.fst ⁻¹' U, f z ∂M) = ∫ z, f z ∂M := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z.1 ∉ tsupport X := fun hz' => hz (hs hz').2
    simp only [f, fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  exact he.trans hf.2

/-- If a positive sum and its right summand are stationary on the same
region, the left summand has zero first variation there as well. -/
theorem StationaryOn.of_add_right (h : StationaryOn (V + G) Ω) (hG : StationaryOn G Ω) :
    StationaryOn V Ω := by
  intro X hX hc hs
  let f (z : Vec D × PlaneMatrix D) :=
    LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
  have hTotal : Integrable f (V + G) ∧ (∫ z, f z ∂(V + G)) = 0 := h X hX hc hs
  have hGraph : Integrable f G ∧ (∫ z, f z ∂G) = 0 := hG X hX hc hs
  have hV : Integrable f V := hTotal.1.mono_measure (Measure.le_add_right le_rfl)
  have hZero := hTotal.2
  rw [integral_add_measure hV hGraph.1, hGraph.2, add_zero] at hZero
  exact ⟨hV,hZero⟩

/-- Subtracting a finite stationary submeasure leaves a locally stationary
positive residual. -/
theorem StationaryOn.sub (hM : StationaryOn M Ω) (hG : StationaryOn G Ω)
    [IsFiniteMeasure G] (hGM : G ≤ M) : StationaryOn (M - G) Ω := by
  apply StationaryOn.of_add_right _ hG
  rwa [Measure.sub_add_cancel_of_le hGM]

private theorem weight_add_varifolds (V G : VarifoldMeasure D) : weight (V + G) = weight V + weight G :=
  Measure.map_add V G measurable_fst

/-- At a center where the residual has density one, local monotonicity
turns the infinitesimal density into the usual Euclidean lower mass. -/
theorem StationaryOn.volumeUnitBall_mul_pow_le_real_ball_of_hasAreaDensity_one {c : Vec D} {R r : ℝ}
    (hV : StationaryOn V (ball c R)) [IsLocallyFiniteMeasure (weight V)]
    (hplanes : ∀ᵐ z ∂V, LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1)
    (hθ : HasAreaDensity N (weight V) c 1) (hr : 0 < r) (hrR : r < R) :
    (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight V).real (ball c r) := by
  have hmono := hV.monotoneOn_normalizedBallMass c hplanes
  have hnorm : (volume : Measure (Vec N)).real (ball 0 1) ≤
      r ^ (-(N : ℤ)) * (weight V).real (ball c r) := by
    apply le_of_tendsto_of_tendsto (areaDensity_one_tendsto_normalizedBallMass hθ) tendsto_const_nhds
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [hpos,hsmall] with ρ hρ hρr using hmono ⟨hρ,hρr.trans hrR⟩ ⟨hr,hrR⟩ hρr.le
  calc
    _ ≤ (r ^ (-(N : ℤ)) * (weight V).real (ball c r)) * r ^ N :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le _)
    _ = _ := by
      rw [zpow_neg, zpow_natCast]
      field_simp [hr.ne']

/-- Where the removed sheet has zero weight on a neighborhood, a regular
point of the original stationary surface transfers its density to the positive
residual. Its residual mass satisfies the density-one lower bound on every
smaller ball strictly inside the common stationary region. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_residual_ball
    (hM : IsMultiplicityOneStationary N M) (hadd : M = V + G)
    {c : Vec D} {R r δ : ℝ} (hG : StationaryOn G (ball c R))
    (hc : c ∈ regularSet N (weight M).support)
    (hδ : 0 < δ) (hzero : weight G (ball c δ) = 0)
    (hr : 0 < r) (hrR : r < R) :
    (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight V).real (ball c r) := by
  have hVle : V ≤ M := hadd ▸ Measure.le_add_right le_rfl
  have hwle : weight V ≤ weight M := Measure.map_mono hVle measurable_fst
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let _ : IsLocallyFiniteMeasure (weight V) := Measure.isLocallyFiniteMeasure_of_le hwle
  have hVG : StationaryOn (V + G) (ball c R) := hadd ▸ hM.2.2.stationaryOn _
  have hV := hVG.of_add_right hG
  have hplanes := ae_mono hVle hM.ae_trace_eq_and_norm_le
  have hθ : HasAreaDensity N (weight V) c 1 := by
    refine (hM.hasAreaDensity_one_of_mem_regularSet hc).congr' ?_
    have hbSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    filter_upwards [hbSmall] with t ht
    have hG0 : weight G (ball c t) = 0 := measure_mono_null (ball_subset_ball ht.le) hzero
    have hMass : weight M (ball c t) = weight V (ball c t) := by
      rw [hadd, weight_add_varifolds, add_apply, hG0, add_zero]
    rw [hMass]
  exact hV.volumeUnitBall_mul_pow_le_real_ball_of_hasAreaDensity_one hplanes hθ hr hrR

/-- The residual lower bound holds at an arbitrary point of the original
support in a neighborhood of zero graph weight. Regular-centered balls
strictly inside the stationary region supply the bound by approximation. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_residual_ball_of_mem_support
    (hM : IsMultiplicityOneStationary N M) (hadd : M = V + G)
    {c : Vec D} {R r δ : ℝ} (hG : StationaryOn G (ball c R))
    (hc : c ∈ (weight M).support)
    (hδ : 0 < δ) (hzero : weight G (ball c δ) = 0)
    (hr : 0 < r) (hrR : r < R) :
    (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight V).real (ball c r) := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  have hVle : V ≤ M := hadd ▸ Measure.le_add_right le_rfl
  have hwV : weight V ≤ weight M := Measure.map_mono hVle measurable_fst
  let _ : IsLocallyFiniteMeasure (weight V) := Measure.isLocallyFiniteMeasure_of_le hwV
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hsmall (s : ℝ) (hs : 0 < s) (hsr : s < r) : ω * s ^ N ≤ (weight V).real (ball c r) := by
    obtain ⟨y,hyReg,hy⟩ := hM.exists_regularPoint_mem_ball hc (lt_min (sub_pos.mpr hsr) (half_pos hδ))
    have hyr : dist y c < r - s := ((mem_ball.mp hy).trans_le (min_le_left _ _))
    have hyδ : dist y c < δ / 2 := ((mem_ball.mp hy).trans_le (min_le_right _ _))
    have hball : ball y s ⊆ ball c r := ball_subset_ball' (by linarith only [hyr])
    have hstationary : ball y (R - dist y c) ⊆ ball c R := ball_subset_ball' (by linarith only [])
    have hsep : ball y (δ / 2) ⊆ ball c δ := ball_subset_ball' (by linarith only [hyδ])
    have hsepZero := measure_mono_null hsep hzero
    have hLower := hM.volumeUnitBall_mul_pow_le_real_residual_ball hadd (hG.mono hstationary)
      hyReg (half_pos hδ) hsepZero hs (by linarith only [hyr,hrR])
    exact hLower.trans (measureReal_mono hball (measure_ball_lt_top (μ := weight V)).ne)
  have hlim : Tendsto (fun s : ℝ => ω * s ^ N) (𝓝[<] r) (𝓝 (ω * r ^ N)) :=
    (continuous_const.mul (continuous_id.pow N)).continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s := nhdsWithin_le_nhds (Ioi_mem_nhds hr)
  have hlt : ∀ᶠ s : ℝ in 𝓝[<] r, s < r := self_mem_nhdsWithin
  filter_upwards [hpos,hlt] with s hs hsr using hsmall s hs hsr

/-- Any bounded region containing the residual ball carries at least the
sum of the removed graph mass there and the residual Euclidean lower mass. -/
theorem IsMultiplicityOneStationary.graph_mass_add_volumeUnitBall_mul_pow_le_real_of_ball_subset
    (hM : IsMultiplicityOneStationary N M) (hadd : M = V + G)
    {c : Vec D} {R r δ : ℝ} (hG : StationaryOn G (ball c R))
    (hc : c ∈ (weight M).support)
    (hδ : 0 < δ) (hzero : weight G (ball c δ) = 0)
    (hr : 0 < r) (hrR : r < R) {B : Set (Vec D)} (hB : Bornology.IsBounded B) (hsub : ball c r ⊆ B) :
    (weight G).real B + (volume : Measure (Vec N)).real (ball 0 1) * r ^ N ≤ (weight M).real B := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  have hVle : V ≤ M := hadd ▸ Measure.le_add_right le_rfl
  have hGle : G ≤ M := hadd ▸ Measure.le_add_left le_rfl
  have hwV : weight V ≤ weight M := Measure.map_mono hVle measurable_fst
  have hwG : weight G ≤ weight M := Measure.map_mono hGle measurable_fst
  let _ : IsLocallyFiniteMeasure (weight V) := Measure.isLocallyFiniteMeasure_of_le hwV
  let _ : IsLocallyFiniteMeasure (weight G) := Measure.isLocallyFiniteMeasure_of_le hwG
  have hMass : (weight M).real B = (weight V).real B + (weight G).real B := by
    rw [hadd, weight_add_varifolds, measureReal_add_apply (hB.measure_lt_top (μ := weight V)).ne
      (hB.measure_lt_top (μ := weight G)).ne]
  rw [hMass, add_comm ((weight V).real B)]
  exact add_le_add le_rfl ((hM.volumeUnitBall_mul_pow_le_real_residual_ball_of_mem_support hadd hG hc hδ hzero hr hrR).trans
    (measureReal_mono hsub (hB.measure_lt_top (μ := weight V)).ne))

end Schauder.Analyticity

