import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryCenteredMassUpper
import Mathlib.Topology.UrysohnsLemma

/-! # Upper bounds on spatial ball masses along a tangent blow-up sequence -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M W : VarifoldMeasure D}

private theorem IsMultiplicityOneStationary.ae_blowup_plane_mem_closedBall
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) (r : ℝ) :
    ∀ᵐ q ∂blowup N M p r, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
  have hMeas : MeasurableSet {q : Vec D × PlaneMatrix D | q.2 ∈ closedBall 0 1} :=
    measurable_snd measurableSet_closedBall
  have hPlane : ∀ᵐ q ∂M, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
    rw [hM.2.1, surfaceVarifold]
    apply (ae_map_iff (aemeasurable_position_tangentProjection_restrict_regularSet N
      (weight M).isClosed_support) hMeas).2
    apply Eventually.of_forall
    intro x
    rw [mem_closedBall, dist_zero_right]
    let P := Submodule.span ℝ (tangentConeAt ℝ (weight M).support x)
    apply P.starProjection.opNorm_le_bound zero_le_one
    intro v
    simpa only [one_mul] using P.norm_starProjection_apply_le v
  let F (q : Vec D × PlaneMatrix D) := (r⁻¹ • (q.1 - p), q.2)
  have hF : Measurable F := by fun_prop
  have hPlane' : ∀ᵐ q ∂M.map F, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 :=
    (ae_map_iff hF.aemeasurable hMeas).2 hPlane
  exact Measure.ae_smul_measure hPlane' _

private noncomputable def ballIndicatorOnVarifold (z : Vec D) (s : ℝ) :
    Vec D × PlaneMatrix D → ℝ :=
  (Prod.fst ⁻¹' ball z s).indicator (fun _ => 1)

private theorem integral_ballIndicatorOnVarifold (V : VarifoldMeasure D) (z : Vec D) (s : ℝ) :
    (∫ q, ballIndicatorOnVarifold z s q ∂V) = (weight V).real (ball z s) := by
  rw [ballIndicatorOnVarifold, integral_indicator_const 1 (measurable_fst measurableSet_ball)]
  simp only [smul_eq_mul, mul_one, Measure.real, weight,
    Measure.map_apply measurable_fst measurableSet_ball]

private theorem integrable_ballIndicatorOnVarifold {V : VarifoldMeasure D} {z : Vec D} {s : ℝ}
    (hs : weight V (ball z s) ≠ ⊤) : Integrable (ballIndicatorOnVarifold z s) V := by
  have hPre : V (Prod.fst ⁻¹' ball z s) ≠ ⊤ := by
    simpa only [weight, Measure.map_apply measurable_fst measurableSet_ball] using hs
  exact (integrableOn_const hPre).integrable_indicator (measurable_fst measurableSet_ball)

/-- In a vaguely convergent sequence of blow-ups, the spatial mass in a fixed ball
is eventually bounded by the tangent mass of a larger concentric ball plus any
positive error. The comparison center is arbitrary in the rescaled coordinates. -/
theorem IsMultiplicityOneStationary.eventually_weight_blowup_ball_lt_tangent_ball_add
    (hM : IsMultiplicityOneStationary N M) [IsLocallyFiniteMeasure (weight W)]
    {p : Vec D} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hV : ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W)))
    (z : Vec D) {s R η : ℝ} (hsR : s < R) (hη : 0 < η) :
    ∀ᶠ i in atTop, (weight (blowup N M p (r i))).real (ball z s) <
      (weight W).real (ball z R) + η := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let K := closedBall z s ×ˢ closedBall (0 : PlaneMatrix D) 1
  let U : Set (Vec D × PlaneMatrix D) := Prod.fst ⁻¹' ball z R
  have hKU : K ⊆ U := fun _ hq => closedBall_subset_ball hsR hq.1
  obtain ⟨f, hf₁, hf₀, hfCompact, hfRange⟩ := exists_continuous_one_zero_of_isCompact
    ((isCompact_closedBall z s).prod (isCompact_closedBall (0 : PlaneMatrix D) 1))
    (isOpen_ball.preimage continuous_fst).isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  have hfUpper (q : Vec D × PlaneMatrix D) : f q ≤ ballIndicatorOnVarifold z R q := by
    by_cases hq : q ∈ U
    · rw [ballIndicatorOnVarifold, indicator_of_mem hq]
      exact (hfRange q).2
    · rw [hf₀ hq, ballIndicatorOnVarifold, indicator_of_notMem hq]
      exact le_rfl
  have hfLower (i : ℕ) :
      ∀ᵐ q ∂blowup N M p (r i), ballIndicatorOnVarifold z s q ≤ f q := by
    filter_upwards [hM.ae_blowup_plane_mem_closedBall p (r i)] with q hq
    by_cases hqs : q ∈ Prod.fst ⁻¹' ball z s
    · rw [ballIndicatorOnVarifold, indicator_of_mem hqs, hf₁ ⟨ball_subset_closedBall hqs, hq⟩]
      exact le_rfl
    · rw [ballIndicatorOnVarifold, indicator_of_notMem hqs]
      exact (hfRange q).1
  have hFin (i : ℕ) (u : ℝ) : weight (blowup N M p (r i)) (ball z u) ≠ ⊤ := by
    have hSub : ball z u ⊆ ball (0 : Vec D) (u + ‖z‖) := by
      apply ball_subset_ball'
      rw [dist_zero_right]
    refine ne_top_of_le_ne_top ?_ (measure_mono hSub)
    rw [weight_blowup_ball_zero N M p _ (hr i)]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr
      (hr i)).ne')) measure_ball_lt_top.ne
  have hfInt {V : VarifoldMeasure D} (hVR : weight V (ball z R) ≠ ⊤) : Integrable f V :=
    (integrable_ballIndicatorOnVarifold hVR).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun q => by
        simpa only [Real.norm_of_nonneg (hfRange q).1] using hfUpper q)
  have hLower (i : ℕ) :
      (weight (blowup N M p (r i))).real (ball z s) ≤ ∫ q, f q ∂blowup N M p (r i) := by
    rw [← integral_ballIndicatorOnVarifold]
    exact integral_mono_ae (integrable_ballIndicatorOnVarifold (hFin i s))
      (hfInt (hFin i R)) (hfLower i)
  have hUpper : (∫ q, f q ∂W) < (weight W).real (ball z R) + η := by
    have hWFin : weight W (ball z R) ≠ ⊤ := measure_ball_lt_top.ne
    have h := integral_mono (hfInt hWFin) (integrable_ballIndicatorOnVarifold hWFin) hfUpper
    rw [integral_ballIndicatorOnVarifold] at h
    exact h.trans_lt (lt_add_of_pos_right _ hη)
  filter_upwards [(hV f f.continuous hfCompact).eventually (Iio_mem_nhds hUpper)] with i hi
  exact (hLower i).trans_lt hi

/-- A tangent supplies one blow-up sequence with the fixed-ball upper bound
for every comparison center and every pair of ordered radii. -/
theorem IsMultiplicityOneStationary.exists_tangentSequence_weight_ball_lt_tangent_ball_add
    (hM : IsMultiplicityOneStationary N M) {p : Vec D} (hTan : W ∈ tangents N M p)
    [IsLocallyFiniteMeasure (weight W)] :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W))) ∧
      ∀ (z : Vec D) (s R η : ℝ), s < R → 0 < η →
        ∀ᶠ i in atTop, (weight (blowup N M p (r i))).real (ball z s) <
          (weight W).real (ball z R) + η := by
  obtain ⟨_, r, hr, h0, hV⟩ := hTan
  exact ⟨r, hr, h0, hV, fun z _ _ _ hsR hη =>
    hM.eventually_weight_blowup_ball_lt_tangent_ball_add hr hV z hsR hη⟩

end Schauder.Analyticity
