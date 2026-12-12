import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryBallMassMonotonicity

/-! # Upper bounds for normalized masses at nearby centers -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M : VarifoldMeasure D}

/-- Monotonicity at `p` transfers an origin-centered mass bound to any
radius `r ≤ R` about `p`, with the exact ball-inclusion factor. -/
theorem normalizedBallMass_le_rescaled_originMass {μ : Measure (Vec D)}
    [IsLocallyFiniteMeasure μ] (p : Vec D)
    (hmono : MonotoneOn (fun s : ℝ => s ^ (-(N : ℤ)) * μ.real (ball p s)) (Ioi 0))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    r ^ (-(N : ℤ)) * μ.real (ball p r) ≤
      ((R + ‖p‖) / R) ^ N *
        ((R + ‖p‖) ^ (-(N : ℤ)) * μ.real (ball 0 (R + ‖p‖))) := by
  have hR : 0 < R := hr.trans_le hrR
  have hsum : 0 < R + ‖p‖ := add_pos_of_pos_of_nonneg hR (norm_nonneg _)
  have hsub : ball p R ⊆ ball (0 : Vec D) (R + ‖p‖) := by
    apply ball_subset_ball'
    rw [dist_zero_right]
  calc
    _ ≤ R ^ (-(N : ℤ)) * μ.real (ball p R) := hmono hr hR hrR
    _ ≤ R ^ (-(N : ℤ)) * μ.real (ball 0 (R + ‖p‖)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (zpow_nonneg hR.le _)
    _ = _ := by
      rw [div_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [hR.ne', hsum.ne']

/-- Stationary multiplicity-one weights satisfy the transfer to nearby
centers at all positive radii. -/
theorem IsMultiplicityOneStationary.normalizedBallMass_le_rescaled_originMass
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    r ^ (-(N : ℤ)) * (weight M).real (ball p r) ≤
      ((R + ‖p‖) / R) ^ N *
        ((R + ‖p‖) ^ (-(N : ℤ)) * (weight M).real (ball 0 (R + ‖p‖))) := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  exact Schauder.Analyticity.normalizedBallMass_le_rescaled_originMass p
    (hM.monotoneOn_normalizedBallMass p) hr hrR

/-- Ball mass in the blow-up is the mass before rescaling times the normalization factor. -/
theorem weight_blowup_ball_zero (N : ℕ) (M : VarifoldMeasure D) (p : Vec D) {r : ℝ} (s : ℝ)
    (hr : 0 < r) :
    weight (blowup N M p r) (ball (0 : Vec D) s) =
      (ENNReal.ofReal r ^ N)⁻¹ * weight M (ball p (r * s)) := by
  let F (z : Vec D × PlaneMatrix D) := (r⁻¹ • (z.1 - p), z.2)
  have hF : Measurable F := by fun_prop
  have hPre : F ⁻¹' (Prod.fst ⁻¹' ball (0 : Vec D) s) = Prod.fst ⁻¹' ball p (r * s) := by
    ext z
    change dist (r⁻¹ • (z.1 - p)) 0 < s ↔ dist z.1 p < r * s
    rw [dist_zero_right, dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_lt_iff₀ hr, mul_comm s r]
  change (((ENNReal.ofReal r ^ N)⁻¹ • M.map F).map Prod.fst) (ball (0 : Vec D) s) =
    (ENNReal.ofReal r ^ N)⁻¹ * (M.map Prod.fst) (ball p (r * s))
  rw [Measure.map_apply measurable_fst measurableSet_ball,
    smul_apply, Measure.map_apply hF (measurable_fst measurableSet_ball), hPre, smul_eq_mul,
    Measure.map_apply measurable_fst measurableSet_ball]

/-- Unit-ball mass in the blow-up is exactly the normalized mass before rescaling. -/
theorem weight_blowup_real_unitBall (N : ℕ) (M : VarifoldMeasure D) (p : Vec D) {r : ℝ}
    (hr : 0 < r) :
    (weight (blowup N M p r)).real (ball (0 : Vec D) 1) =
      r ^ (-(N : ℤ)) * (weight M).real (ball p r) := by
  rw [Measure.real, weight_blowup_ball_zero N M p 1 hr, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, zpow_neg, zpow_natCast]
  rfl

private theorem IsMultiplicityOneStationary.ae_norm_plane_le_one
    (hM : IsMultiplicityOneStationary N M) :
    ∀ᵐ z ∂M, ‖z.2‖ ≤ 1 := by
  have hP := aemeasurable_position_tangentProjection_restrict_regularSet N
    (weight M).isClosed_support
  have hs : MeasurableSet {z : Vec D × PlaneMatrix D | ‖z.2‖ ≤ (1 : ℝ)} :=
    (isClosed_le continuous_snd.norm continuous_const).measurableSet
  rw [hM.2.1]
  apply (ae_map_iff hP hs).2
  apply Eventually.of_forall
  intro x
  let P := Submodule.span ℝ (tangentConeAt ℝ (weight M).support x)
  change ‖P.starProjection‖ ≤ 1
  apply P.starProjection.opNorm_le_bound zero_le_one
  intro v
  simpa only [one_mul] using P.norm_starProjection_apply_le v

private theorem IsMultiplicityOneStationary.ae_norm_plane_blowup_le_one
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) (r : ℝ) :
    ∀ᵐ z ∂blowup N M p r, ‖z.2‖ ≤ 1 := by
  let F (z : Vec D × PlaneMatrix D) := (r⁻¹ • (z.1 - p), z.2)
  have hF : Measurable F := by fun_prop
  have hs : MeasurableSet {z : Vec D × PlaneMatrix D | ‖z.2‖ ≤ (1 : ℝ)} :=
    (isClosed_le continuous_snd.norm continuous_const).measurableSet
  have hPlane : ∀ᵐ z ∂M.map F, ‖z.2‖ ≤ 1 :=
    (ae_map_iff hF.aemeasurable hs).2 hM.ae_norm_plane_le_one
  exact Measure.ae_smul_measure hPlane _

private noncomputable def spatialBallIndicator (D : ℕ) (s : ℝ) : Vec D × PlaneMatrix D → ℝ :=
  (Prod.fst ⁻¹' ball (0 : Vec D) s).indicator (fun _ => 1)

private theorem integral_spatialBallIndicator (V : VarifoldMeasure D) (s : ℝ) :
    (∫ z, spatialBallIndicator D s z ∂V) = (weight V).real (ball 0 s) := by
  rw [spatialBallIndicator, integral_indicator_const 1 (measurable_fst measurableSet_ball)]
  simp only [smul_eq_mul, mul_one, Measure.real, weight,
    Measure.map_apply measurable_fst measurableSet_ball]

private theorem integrable_spatialBallIndicator (V : VarifoldMeasure D) (s : ℝ)
    (hs : weight V (ball 0 s) ≠ ⊤) : Integrable (spatialBallIndicator D s) V := by
  have hpre : V (Prod.fst ⁻¹' ball (0 : Vec D) s) ≠ ⊤ := by
    simpa only [weight, Measure.map_apply measurable_fst measurableSet_ball] using hs
  exact (integrableOn_const hpre).integrable_indicator (measurable_fst measurableSet_ball)

/-- Every origin-scale tail is bounded from above by the mass of a
slightly larger spatial ball in a tangent, plus an arbitrary error.
The plane cutoff is one on the projection coordinates of the blow-ups. -/
theorem IsMultiplicityOneStationary.eventually_normalizedOriginMass_lt_tangent_ball_add
    (hM : IsMultiplicityOneStationary N M) {W : VarifoldMeasure D}
    (hTan : W ∈ tangents N M 0) [IsLocallyFiniteMeasure (weight W)] {R η : ℝ}
    (hR : 1 < R) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ^ (-(N : ℤ)) * (weight M).real (ball 0 r) < (weight W).real (ball 0 R) + η := by
  obtain ⟨_, r, hr, _, hV⟩ := hTan
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let g (z : Vec D × PlaneMatrix D) :=
    Real.smoothTransition ((R - ‖z.1‖) / (R - 1)) * Real.smoothTransition (2 - ‖z.2‖)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hge (z : Vec D × PlaneMatrix D) : 0 ≤ g z :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hle (z : Vec D × PlaneMatrix D) : g z ≤ spatialBallIndicator D R z := by
    by_cases hz : z.1 ∈ ball (0 : Vec D) R
    · rw [spatialBallIndicator, indicator_of_mem (show z ∈ Prod.fst ⁻¹' ball (0 : Vec D) R from hz)]
      exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hnorm : R ≤ ‖z.1‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hz
      rw [spatialBallIndicator,
        indicator_of_notMem (show z ∉ Prod.fst ⁻¹' ball (0 : Vec D) R from hz)]
      exact (show g z = 0 by
        unfold g
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hnorm) (sub_nonneg.mpr hR.le)), zero_mul]).le
  have hgc : HasCompactSupport g := by
    refine (isCompact_closedBall (0 : Vec D × PlaneMatrix D) (max R 2)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ isClosed_closedBall)
    intro z hz
    have hz₁ : ‖z.1‖ ≤ R := by
      by_contra! h
      have hball : z.1 ∉ ball (0 : Vec D) R := by
        simpa only [mem_ball, dist_zero_right, not_lt] using h.le
      apply hz
      apply le_antisymm ?_ (hge z)
      simpa only [spatialBallIndicator,
        indicator_of_notMem (show z ∉ Prod.fst ⁻¹' ball (0 : Vec D) R from hball)] using hle z
    have hz₂ : ‖z.2‖ ≤ 2 := by
      by_contra! h
      exact hz (by simp only [g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero])
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hz₁.trans (le_max_left _ _), hz₂.trans (le_max_right _ _)⟩
  have hFin (i : ℕ) (s : ℝ) : weight (blowup N M 0 (r i)) (ball 0 s) ≠ ⊤ := by
    rw [weight_blowup_ball_zero N M 0 s (hr i)]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr (hr i)).ne')) measure_ball_lt_top.ne
  have hLower (i : ℕ) :
      (r i) ^ (-(N : ℤ)) * (weight M).real (ball 0 (r i)) ≤
        ∫ z, g z ∂(blowup N M 0 (r i)) := by
    rw [← weight_blowup_real_unitBall N M 0 (hr i), ← integral_spatialBallIndicator]
    have hgi : Integrable g (blowup N M 0 (r i)) :=
      (integrable_spatialBallIndicator _ R (hFin i R)).mono' hg.aestronglyMeasurable
        (Eventually.of_forall (fun z => by simpa only [Real.norm_of_nonneg (hge z)] using hle z))
    apply integral_mono_ae (integrable_spatialBallIndicator _ 1 (hFin i 1)) hgi
    filter_upwards [hM.ae_norm_plane_blowup_le_one 0 (r i)] with z hz
    by_cases hz₁ : z.1 ∈ ball (0 : Vec D) 1
    · have hnorm : ‖z.1‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz₁
      have h₁ : 1 ≤ (R - ‖z.1‖) / (R - 1) :=
        (le_div_iff₀ (sub_pos.mpr hR)).2 (by linarith)
      have h₂ : 1 ≤ 2 - ‖z.2‖ := by linarith
      simp only [spatialBallIndicator, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' ball (0 : Vec D) 1 from hz₁), g,
        Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, one_mul, le_rfl]
    · simpa only [spatialBallIndicator, indicator_of_notMem
        (show z ∉ Prod.fst ⁻¹' ball (0 : Vec D) 1 from hz₁)] using hge z
  have hUpper : (∫ z, g z ∂W) ≤ (weight W).real (ball 0 R) := by
    rw [← integral_spatialBallIndicator]
    exact integral_mono (hg.integrable_of_hasCompactSupport hgc)
      (integrable_spatialBallIndicator W R measure_ball_lt_top.ne) hle
  have hLim := hV g hg hgc
  have hUpper' : ∫ z, g z ∂W < (weight W).real (ball 0 R) + η := by linarith only [hUpper, hη]
  obtain ⟨i, hi⟩ := (hLim.eventually (Iio_mem_nhds hUpper')).exists
  have hCut : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r i := nhdsWithin_le_nhds (Iio_mem_nhds (hr i))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos, hCut] with t ht hti
  exact ((hM.monotoneOn_normalizedBallMass 0 ht (hr i) hti.le).trans (hLower i)).trans_lt hi

/-- If the tangent gives zero mass to the unit sphere, its unit-ball mass
is an asymptotic upper bound for the normalized origin masses. -/
theorem IsMultiplicityOneStationary.eventually_normalizedOriginMass_lt_tangent_unitBall_add
    (hM : IsMultiplicityOneStationary N M) {W : VarifoldMeasure D}
    (hTan : W ∈ tangents N M 0) [IsLocallyFiniteMeasure (weight W)]
    (hSphere : weight W (sphere (0 : Vec D) 1) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ^ (-(N : ℤ)) * (weight M).real (ball 0 r) < (weight W).real (ball 0 1) + η := by
  have hClosed : weight W (closedBall (0 : Vec D) 1) = weight W (ball 0 1) := by
    refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
    rw [← ball_union_sphere]
    exact (measure_union_le _ _).trans_eq (by rw [hSphere, add_zero])
  have hLimit : Tendsto (fun s : ℝ => weight W (ball (0 : Vec D) s)) (𝓝[>] 1)
      (𝓝 (weight W (closedBall 0 1))) := by
    rw [closedBall_eq_bInter_ball]
    exact tendsto_measure_biInter_gt (s := fun s => ball (0 : Vec D) s)
      (fun _ _ => measurableSet_ball.nullMeasurableSet)
      (fun _ _ _ h => ball_subset_ball h) ⟨2, by norm_num, measure_ball_lt_top.ne⟩
  have hFin : weight W (closedBall (0 : Vec D) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hReal : Tendsto (fun s : ℝ => (weight W).real (ball (0 : Vec D) s)) (𝓝[>] 1)
      (𝓝 ((weight W).real (ball 0 1))) := by
    simpa only [Function.comp_def, Measure.real, hClosed] using
      (ENNReal.continuousAt_toReal hFin).tendsto.comp hLimit
  have hRoom : (weight W).real (ball (0 : Vec D) 1) <
      (weight W).real (ball 0 1) + η / 2 := by linarith only [hη]
  have hR : ∀ᶠ R : ℝ in 𝓝[>] 1, 1 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hNear⟩ := (hR.and (hReal.eventually (Iio_mem_nhds hRoom))).exists
  filter_upwards [hM.eventually_normalizedOriginMass_lt_tangent_ball_add hTan hR (half_pos hη)]
    with r hr
  linarith only [hr, hNear]

/-- In a sufficiently small origin neighborhood, the tangent unit-ball
mass gives a uniform upper budget for nearby centers at all smaller radii. -/
theorem IsMultiplicityOneStationary.exists_uniform_normalizedBallMass_lt_tangent_unitBall
    (hM : IsMultiplicityOneStationary N M) {W : VarifoldMeasure D}
    (hTan : W ∈ tangents N M 0) [IsLocallyFiniteMeasure (weight W)]
    (hSphere : weight W (sphere (0 : Vec D) 1) = 0) {κ η : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Vec D, ‖p‖ ≤ κ * R → ∀ r : ℝ, 0 < r → r ≤ R →
      r ^ (-(N : ℤ)) * (weight M).real (ball p r) <
        (1 + κ) ^ N * ((weight W).real (ball 0 1) + η) := by
  have hEvent := hM.eventually_normalizedOriginMass_lt_tangent_unitBall_add hTan hSphere hη
  obtain ⟨b, hb, hSmall⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hEvent
  let R : ℝ := b / (2 + κ)
  have hDen : 0 < 2 + κ := by linarith
  have hR : 0 < R := div_pos hb hDen
  have hReq : R * (2 + κ) = b := div_mul_cancel₀ _ hDen.ne'
  refine ⟨R, hR, fun p hp r hr hrR => ?_⟩
  have hsum : 0 < R + ‖p‖ := add_pos_of_pos_of_nonneg hR (norm_nonneg _)
  have hsumB : R + ‖p‖ < b := by nlinarith only [hp, hReq, hR]
  have hUpper := hSmall ⟨hsum, hsumB⟩
  have hFactor : (R + ‖p‖) / R ≤ 1 + κ :=
    (div_le_iff₀ hR).2 (by nlinarith only [hp])
  have hFactor_pos : 0 < (R + ‖p‖) / R := div_pos hsum hR
  have hMassNonneg : 0 ≤ (weight W).real (ball (0 : Vec D) 1) + η :=
    add_nonneg ENNReal.toReal_nonneg hη.le
  exact ((hM.normalizedBallMass_le_rescaled_originMass p hr hrR).trans_lt
    (mul_lt_mul_of_pos_left hUpper (pow_pos hFactor_pos N))).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hFactor_pos.le hFactor N) hMassNonneg)

end Schauder.Analyticity
