import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySeparatedMassBudget

/-! # A local mass threshold for two separated sheets -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set

variable {D N : ℕ} {M : VarifoldMeasure D} {U W : Set (Vec D)}

/-- If a support point is within half a comparison radius of a relatively
clopen sheet, a near-unit upper mass bound puts the point on that sheet.
Both contributions are measured inside the same ambient ball. -/
theorem IsMultiplicityOneStationary.mem_of_clopen_graph_near_unit_mass
    (hM : IsMultiplicityOneStationary N M) (hU : IsOpen U) (hW : MeasurableSet W)
    (hRel : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)))
    {x y : Vec D} (hx : x ∈ (weight M).support) (hy : y ∈ (weight M).support ∩ U)
    (hyW : y ∈ W) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hIn : ball x R ⊆ U) (hxy : dist y x ≤ r / 2)
    (hUpper : (weight M).real (ball x r) <
      (1 + (1 / 2 : ℝ) ^ N) * (volume : Measure (Vec N)).real (ball 0 1) * r ^ N) : x ∈ W := by
  let G := M.restrict (Prod.fst ⁻¹' W)
  let V := M.restrict (Prod.fst ⁻¹' Wᶜ)
  obtain ⟨_, hV, hAdd⟩ : StationaryOn G U ∧ StationaryOn V U ∧ M = V + G :=
    (hM.2.2.stationaryOn U).restrict_fst_split_of_isClopen_in_support hW hRel
  have hClosed : IsClosed ((↑) ⁻¹' Wᶜ : Set ↥((weight M).support ∩ U)) := by
    simpa only [preimage_compl] using hRel.isOpen.isClosed_compl
  obtain ⟨δ, hδ, hZero⟩ :=
    exists_weight_restrict_ball_eq_zero_of_isClosed_in_support hU hClosed hy (by simpa using hyW)
  have hZeroV : weight V (ball y δ) = 0 := by
    rw [show weight V = (weight M).restrict Wᶜ from weight_restrict_fst hW.compl]
    exact hZero
  let R' := R - dist y x
  have hyBall : ball y R' ⊆ ball x R :=
    ball_subset_ball' (by dsimp [R']; linarith only [])
  have hyIn : ball y R' ⊆ U := hyBall.trans hIn
  have hLower := hM.volumeUnitBall_mul_pow_le_real_residual_ball_of_mem_support
    (show M = G + V by rw [add_comm]; exact hAdd) (hV.mono hyIn) hy.1 hδ hZeroV
    (half_pos hr) (show r / 2 < R' by dsimp [R']; linarith only [hrR, hxy])
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  have hGle : weight G ≤ weight M := Measure.map_mono Measure.restrict_le_self measurable_fst
  let _ : IsLocallyFiniteMeasure (weight G) := Measure.isLocallyFiniteMeasure_of_le hGle
  have hSub : ball y (r / 2) ⊆ ball x r := ball_subset_ball' (by linarith only [hxy])
  have hGraph := hLower.trans (measureReal_mono hSub (measure_ball_lt_top (μ := weight G)).ne)
  rw [show weight G = (weight M).restrict W from weight_restrict_fst hW] at hGraph
  refine hM.mem_of_clopen_graph_mass_budget hU hW hRel hx hr hrR hIn
    isBounded_ball Subset.rfl (hUpper.trans_le ?_)
  have hPow : (r / 2) ^ N = (1 / 2 : ℝ) ^ N * r ^ N := by
    rw [← mul_pow, show (1 / 2 : ℝ) * r = r / 2 by ring]
  rw [show (1 + (1 / 2 : ℝ) ^ N) * (volume : Measure (Vec N)).real (ball 0 1) * r ^ N =
    (volume : Measure (Vec N)).real (ball 0 1) * (r / 2) ^ N +
      (volume : Measure (Vec N)).real (ball 0 1) * r ^ N by rw [hPow]; ring]
  exact add_le_add_left hGraph _

end Schauder.Analyticity
