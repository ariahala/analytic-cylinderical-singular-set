import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelSphereMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonRegularPointDensity
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryTangentBallMassUpper

/-! # Density at regular points of Simon's comparison cylinder -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d n N : ℕ} {Γ : Set (Vec d)} {M : VarifoldMeasure (d + n)}

/-- At a regular point the spatial weight of the closed model cylinder has
density one by its regular-area representation. -/
theorem hasAreaDensity_one_of_mem_regularSet_modelCylinder
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {z : Vec (d + n)} (hz : z ∈ regularSet N (modelCylinder Γ n)) :
    HasAreaDensity N (weight (surfaceVarifold N (modelCylinder Γ n))) z 1 := by
  have hClosed : IsClosed (modelCylinder Γ n) :=
    ((isClosed_radialCone_of_compact hΓ hsphere).prod isClosed_univ).preimage
      (splitCoords d n).continuous
  exact hasAreaDensity_one_of_mem_regularSet_of_eq_regularArea
    (weight_surfaceVarifold_of_aemeasurable N _
      (aemeasurable_tangentProjection_restrict_regularSet N hClosed)) hz

/-- At a density-one point of a tangent, every sufficiently small fixed rescaled
ball eventually has mass below `1 + η` times the Euclidean `N`-ball mass along
the given vaguely convergent sequence. -/
theorem IsMultiplicityOneStationary.exists_pos_eventually_weight_blowup_ball_lt_of_tangent_density_one
    {D : ℕ} {M W : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    [IsLocallyFiniteMeasure (weight W)] {p z : Vec D}
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hV : ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W)))
    (hOne : HasAreaDensity N (weight W) z 1) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      ∀ᶠ i in atTop, (weight (blowup N M p (r i))).real (ball z s) <
        (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * s ^ N := by
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos (volume : Measure (Vec N)) 0 zero_lt_one).ne'
      measure_ball_ne_top
  have hDensity : Tendsto (fun u : ℝ => (weight W).real (ball z u) / (ω * u ^ N))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (ENNReal.continuousAt_toReal (x := (1 : ℝ≥0∞)) (by simp)).tendsto.comp
      hOne
    rw [ENNReal.toReal_one] at h
    refine h.congr' ?_
    filter_upwards [show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin] with u hu
    simp only [Function.comp_def, Measure.real, ω, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hu.le]
  have hEvent := hDensity.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + η / 2 by linarith))
  obtain ⟨s₀, hs₀, hSmall⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hEvent
  refine ⟨s₀, hs₀, fun s hs hss₀ => ?_⟩
  let G (u : ℝ) := (1 + η / 2) * ω * u ^ N
  let B := (1 + η) * ω * s ^ N
  have hBudget : G s < B :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hω) (pow_pos hs N)
  have hG : Continuous G := by unfold G; fun_prop
  have hGnear : ∀ᶠ u in 𝓝[>] s, G u < B :=
    hG.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds hBudget)
  have hBelow : ∀ᶠ u in 𝓝[>] s, u < s₀ := nhdsWithin_le_nhds (Iio_mem_nhds hss₀)
  have hAbove : ∀ᶠ u in 𝓝[>] s, s < u := self_mem_nhdsWithin
  obtain ⟨R, hR, hR₀, hRG⟩ := (hAbove.and (hBelow.and hGnear)).exists
  have hRpos := hs.trans hR
  have hLt : (weight W).real (ball z R) < B := calc
    _ < (1 + η / 2) * (ω * R ^ N) :=
      (div_lt_iff₀ (mul_pos hω (pow_pos hRpos N))).mp (hSmall ⟨hRpos, hR₀⟩)
    _ = G R := (mul_assoc _ _ _).symm
    _ < B := hRG
  let gap := (B - (weight W).real (ball z R)) / 2
  have hGap : 0 < gap := half_pos (sub_pos.mpr hLt)
  filter_upwards [hM.eventually_weight_blowup_ball_lt_tangent_ball_add hr hV z hR hGap]
    with i hi
  change (weight (blowup N M p (r i))).real (ball z s) < B
  dsimp only [gap] at hi
  linarith only [hi, hLt]

/-- At a regular model point, every sufficiently small fixed rescaled ball
eventually has mass below `1 + η` times the Euclidean `N`-ball mass along
a sequence realizing the model as a tangent. -/
theorem IsMultiplicityOneStationary.exists_tangentSequence_eventually_weight_ball_lt_of_regular_modelCylinder
    (hM : IsMultiplicityOneStationary N M)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {p z : Vec (d + n)} (hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M p)
    (hz : z ∈ regularSet N (modelCylinder Γ n)) {η : ℝ} (hη : 0 < η) :
    let W := surfaceVarifold N (modelCylinder Γ n)
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W))) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
        ∀ᶠ i in atTop, (weight (blowup N M p (r i))).real (ball z s) <
          (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * s ^ N := by
  let W := surfaceVarifold N (modelCylinder Γ n)
  let _ : IsLocallyFiniteMeasure (weight W) :=
    (modelCylinder_tangent_weight_locallyFinite_and_sphere_zero hΓ hsphere hTan).1
  obtain ⟨_, r, hr, h0, hV⟩ := hTan
  exact ⟨r, hr, h0, hV, hM.exists_pos_eventually_weight_blowup_ball_lt_of_tangent_density_one hr hV
    (hasAreaDensity_one_of_mem_regularSet_modelCylinder hΓ hsphere hz) hη⟩

end Schauder.Analyticity
