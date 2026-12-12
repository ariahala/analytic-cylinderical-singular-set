import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelRegularDensity

/-! # Simultaneous mass bounds on finitely many regular model patches -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d n N : ℕ} {Γ : Set (Vec d)} {M : VarifoldMeasure (d + n)}

/-- For finitely many regular model points, a single tangent sequence satisfies
all the near-unit patch mass bounds eventually. Each fixed patch radius can be
chosen below its prescribed positive cap. -/
theorem IsMultiplicityOneStationary.exists_tangentSequence_eventually_weight_ball_lt_of_finite_regular_modelCylinder
    (hM : IsMultiplicityOneStationary N M)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {p : Vec (d + n)} (hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M p)
    {ι : Type*} [Finite ι] (z : ι → Vec (d + n))
    (hz : ∀ j, z j ∈ regularSet N (modelCylinder Γ n))
    (sMax : ι → ℝ) (hMax : ∀ j, 0 < sMax j) {η : ℝ} (hη : 0 < η) :
    let W := surfaceVarifold N (modelCylinder Γ n)
    ∃ (r : ℕ → ℝ) (s : ι → ℝ), (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W))) ∧
      (∀ j, 0 < s j ∧ s j < sMax j) ∧
      ∀ᶠ i in atTop, ∀ j, (weight (blowup N M p (r i))).real (ball (z j) (s j)) <
        (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * s j ^ N := by
  let W := surfaceVarifold N (modelCylinder Γ n)
  let _ : IsLocallyFiniteMeasure (weight W) :=
    (modelCylinder_tangent_weight_locallyFinite_and_sphere_zero hΓ hsphere hTan).1
  obtain ⟨_, r, hr, h0, hV⟩ := hTan
  have hPatch (j : ι) := hM.exists_pos_eventually_weight_blowup_ball_lt_of_tangent_density_one hr hV
    (hasAreaDensity_one_of_mem_regularSet_modelCylinder hΓ hsphere (hz j)) hη
  choose s₀ hs₀ hMass using hPatch
  let s (j : ι) := min (s₀ j) (sMax j) / 2
  have hMin (j : ι) : 0 < min (s₀ j) (sMax j) := lt_min (hs₀ j) (hMax j)
  have hs (j : ι) : 0 < s j := half_pos (hMin j)
  have hlt (j : ι) : s j < min (s₀ j) (sMax j) := half_lt_self_iff.mpr (hMin j)
  refine ⟨r, s, hr, h0, hV, fun j => ⟨hs j, (hlt j).trans_le (min_le_right _ _)⟩, ?_⟩
  exact eventually_all.mpr fun j => hMass j (s j) (hs j) ((hlt j).trans_le (min_le_left _ _))

end Schauder.Analyticity
