import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonFiniteModelPatchMass

/-! # Nearby-center mass budgets on the selected rescaled patches -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D d n N : ℕ} {Γ : Set (Vec d)}

/-- Spatial balls in the blow-up correspond to balls at their inverse-rescaled centers. -/
theorem weight_blowup_ball (N : ℕ) (M : VarifoldMeasure D) (p z : Vec D) {r : ℝ} (s : ℝ)
    (hr : 0 < r) :
    weight (blowup N M p r) (ball z s) =
      (ENNReal.ofReal r ^ N)⁻¹ * weight M (ball (p + r • z) (r * s)) := by
  let F (q : Vec D × PlaneMatrix D) := (r⁻¹ • (q.1 - p), q.2)
  have hF : Measurable F := by fun_prop
  have hPre : F ⁻¹' (Prod.fst ⁻¹' ball z s) = Prod.fst ⁻¹' ball (p + r • z) (r * s) := by
    ext q
    change dist (r⁻¹ • (q.1 - p)) z < s ↔ dist q.1 (p + r • z) < r * s
    have hShift : (r⁻¹ • (q.1 - p)) - z = r⁻¹ • (q.1 - (p + r • z)) := by
      rw [sub_add_eq_sub_sub, smul_sub r⁻¹ (q.1 - p) (r • z), inv_smul_smul₀ hr.ne']
    simp only [dist_eq_norm, hShift, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [← div_eq_inv_mul, div_lt_iff₀ hr, mul_comm s r]
  change (((ENNReal.ofReal r ^ N)⁻¹ • M.map F).map Prod.fst) (ball z s) =
    (ENNReal.ofReal r ^ N)⁻¹ * (M.map Prod.fst) (ball (p + r • z) (r * s))
  rw [Measure.map_apply measurable_fst measurableSet_ball,
    smul_apply, Measure.map_apply hF (measurable_fst measurableSet_ball), hPre, smul_eq_mul,
    Measure.map_apply measurable_fst measurableSet_ball]

/-- Transport normalized ball monotonicity to any center of the rescaled coordinates. -/
theorem IsMultiplicityOneStationary.monotoneOn_normalizedBallMass_blowup
    {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (p z : Vec D) {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun s : ℝ => s ^ (-(N : ℤ)) * (weight (blowup N M p r)).real (ball z s))
      (Ioi 0) := by
  have hEq (s : ℝ) :
      s ^ (-(N : ℤ)) * (weight (blowup N M p r)).real (ball z s) =
        (r * s) ^ (-(N : ℤ)) * (weight M).real (ball (p + r • z) (r * s)) := by
    simp only [Measure.real, weight_blowup_ball N M p z s hr, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, zpow_neg,
      zpow_natCast, mul_pow, mul_inv]
    ac_rfl
  intro a ha b hb hab
  change a ^ (-(N : ℤ)) * (weight (blowup N M p r)).real (ball z a) ≤
    b ^ (-(N : ℤ)) * (weight (blowup N M p r)).real (ball z b)
  rw [hEq a, hEq b]
  exact hM.monotoneOn_normalizedBallMass (p + r • z) (mul_pos hr ha) (mul_pos hr hb)
    (mul_le_mul_of_nonneg_left hab hr.le)

/-- Along one tangent sequence, each selected regular model patch has a uniform
near-unit upper mass budget over nearby centers and all smaller rescaled radii
that fit in that patch. -/
theorem IsMultiplicityOneStationary.exists_tangentSequence_eventually_nearbyBallMass_lt_of_finite_regular_modelCylinder
    {M : VarifoldMeasure (d + n)} (hM : IsMultiplicityOneStationary N M)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {p : Vec (d + n)} (hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M p)
    {ι : Type*} [Finite ι] (z : ι → Vec (d + n))
    (hz : ∀ j, z j ∈ regularSet N (modelCylinder Γ n))
    (sMax : ι → ℝ) (hMax : ∀ j, 0 < sMax j) {η : ℝ} (hη : 0 < η) :
    let W := surfaceVarifold N (modelCylinder Γ n)
    ∃ (δ : ℝ) (r : ℕ → ℝ) (s : ι → ℝ), 0 < δ ∧ δ < 1 / 2 ∧
      (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W))) ∧
      (∀ j, 0 < s j ∧ s j < sMax j) ∧
      ∀ᶠ i in atTop, ∀ (j : ι) (c : Vec (d + n)) (t : ℝ),
        dist c (z j) ≤ δ * s j → 0 < t → t ≤ (1 - δ) * s j →
        (weight (blowup N M p (r i))).real (ball c t) <
          (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * t ^ N := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let coefficient (δ : ℝ) := (1 + η) * (1 - δ) ^ N
  have hContinuous : Continuous coefficient := by unfold coefficient; fun_prop
  have hAtZero : 1 + η / 2 < coefficient 0 := by
    simp only [coefficient, sub_zero, one_pow, mul_one]
    linarith
  have hOpen : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 + η / 2 < coefficient δ :=
    hContinuous.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds hAtZero)
  have hRange : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ, hCoefficient⟩ := (hRange.and hOpen).exists
  obtain ⟨r, s, hr, h0, hV, hs, hMass⟩ :=
    hM.exists_tangentSequence_eventually_weight_ball_lt_of_finite_regular_modelCylinder
      hΓ hsphere hTan z hz sMax hMax (half_pos hη)
  refine ⟨δ, r, s, hδ.1, hδ.2, hr, h0, hV, hs, ?_⟩
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos (volume : Measure (Vec N)) 0 zero_lt_one).ne'
      measure_ball_ne_top
  filter_upwards [hMass] with i hi j c t hNear ht htR
  let V := weight (blowup N M p (r i))
  let R := (1 - δ) * s j
  have hR : 0 < R := ht.trans_le htR
  have hBall : ball c R ⊆ ball (z j) (s j) := by
    apply ball_subset_ball'
    calc
      R + dist c (z j) ≤ R + δ * s j := add_le_add_right hNear _
      _ = s j := by dsimp [R]; ring
  have hFin : V (ball (z j) (s j)) ≠ ⊤ := by
    change weight (blowup N M p (r i)) (ball (z j) (s j)) ≠ ⊤
    rw [weight_blowup_ball N M p (z j) (s j) (hr i)]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr (hr i)).ne')) measure_ball_lt_top.ne
  have hInflate : (1 + η / 2) * ω * s j ^ N < (1 + η) * ω * R ^ N := calc
    _ = (1 + η / 2) * (ω * s j ^ N) := mul_assoc _ _ _
    _ < coefficient δ * (ω * s j ^ N) :=
      mul_lt_mul_of_pos_right hCoefficient (mul_pos hω (pow_pos (hs j).1 N))
    _ = _ := by dsimp [coefficient, R]; rw [mul_pow]; ring
  have hAtR : V.real (ball c R) < (1 + η) * ω * R ^ N :=
    ((measureReal_mono hBall hFin).trans_lt (hi j)).trans hInflate
  have hNormalized : R ^ (-(N : ℤ)) * V.real (ball c R) < (1 + η) * ω := calc
    _ < R ^ (-(N : ℤ)) * ((1 + η) * ω * R ^ N) :=
      mul_lt_mul_of_pos_left hAtR (zpow_pos hR _)
    _ = _ := by rw [zpow_neg, zpow_natCast]; field_simp [hR.ne']
  have hMono := hM.monotoneOn_normalizedBallMass_blowup p c (hr i) ht hR htR
  calc
    V.real (ball c t) = (t ^ (-(N : ℤ)) * V.real (ball c t)) * t ^ N := by
      rw [zpow_neg, zpow_natCast]
      field_simp [ht.ne']
    _ < (1 + η) * ω * t ^ N := mul_lt_mul_of_pos_right (hMono.trans_lt hNormalized) (pow_pos ht N)

end Schauder.Analyticity
