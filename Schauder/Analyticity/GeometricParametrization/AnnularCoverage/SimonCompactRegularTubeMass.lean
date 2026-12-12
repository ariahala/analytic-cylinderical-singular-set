import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNearbyModelPatchMass
import Mathlib.Topology.MetricSpace.Thickening

/-! # A uniform mass budget on a compact regular tube along a tangent sequence -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D d n N : ℕ} {Γ : Set (Vec d)}

private theorem real_ball_lt_of_normalizedMass_monotone_of_subset {μ : Measure (Vec D)}
    {c z : Vec D} {t R s A : ℝ}
    (hMono : MonotoneOn (fun u : ℝ => u ^ (-(N : ℤ)) * μ.real (ball c u)) (Ioi 0))
    (hFinite : μ (ball z s) ≠ ⊤) (hSub : ball c R ⊆ ball z s)
    (ht : 0 < t) (htR : t ≤ R) (hBudget : μ.real (ball z s) < A * R ^ N) :
    μ.real (ball c t) < A * t ^ N := by
  have hR : 0 < R := ht.trans_le htR
  have hRatio : μ.real (ball c t) / t ^ N ≤ μ.real (ball c R) / R ^ N := by
    simpa only [div_eq_mul_inv, zpow_neg, zpow_natCast, mul_comm] using hMono ht hR htR
  have hBound : μ.real (ball c R) / R ^ N < A :=
    (div_lt_iff₀ (pow_pos hR N)).2 ((measureReal_mono hSub hFinite).trans_lt hBudget)
  exact (div_lt_iff₀ (pow_pos ht N)).1 (hRatio.trans_lt hBound)

/-- Along a given sequence of blow-ups converging to a tangent, a compact set of
density-one points admits a closed tube with a single positive radius cutoff
for the near-unit upper mass budget. -/
theorem IsMultiplicityOneStationary.exists_cthickening_eventually_weight_blowup_ball_lt_of_density_one
    {M W : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    [IsLocallyFiniteMeasure (weight W)] {p : Vec D} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hV : ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W)))
    {K : Set (Vec D)} (hK : IsCompact K) (hOne : ∀ z ∈ K, HasAreaDensity N (weight W) z 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
      ∀ᶠ i in atTop, ∀ c ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (weight (blowup N M p (r i))).real (ball c t) <
          (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * t ^ N := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let coefficient (a : ℝ) := (1 + η) * (1 - a) ^ N
  have hContinuous : Continuous coefficient := by unfold coefficient; fun_prop
  have hAtZero : 1 + η / 2 < coefficient 0 := by
    simp only [coefficient, sub_zero, one_pow, mul_one]
    linarith
  have hOpen : ∀ᶠ a in 𝓝[>] (0 : ℝ), 1 + η / 2 < coefficient a :=
    hContinuous.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds hAtZero)
  have hRange : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a, ha, hCoefficient⟩ := (hRange.and hOpen).exists
  have hBudget (j : K) := hM.exists_pos_eventually_weight_blowup_ball_lt_of_tangent_density_one
    hr hV (hOne j.val j.property) (half_pos hη)
  choose s₀ hs₀ hMass using hBudget
  let s (j : K) := s₀ j / 2
  have hs (j : K) : 0 < s j := half_pos (hs₀ j)
  let U (j : K) := ball (j : Vec D) (a * s j)
  have hCover : K ⊆ ⋃ j, U j := fun c hc =>
    mem_iUnion.mpr ⟨⟨c, hc⟩, mem_ball_self (mul_pos ha.1 (hs ⟨c, hc⟩))⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hCover
  obtain ⟨δ, hδ, hTube⟩ := hK.exists_cthickening_subset_open
    (isOpen_biUnion (fun j _ => (isOpen_ball : IsOpen (U j)))) hF
  have hCompactTube : IsCompact (cthickening δ K) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  let R (j : K) := (1 - a) * s j
  have hR (j : K) : 0 < R j := mul_pos (sub_pos.mpr ha.2) (hs j)
  have hCommon : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j ∈ F, u < R j :=
    (eventually_all_finset F).mpr fun j _ => nhdsWithin_le_nhds (Iio_mem_nhds (hR j))
  have hPos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨t₀, ht₀, hRadius⟩ := (hPos.and hCommon).exists
  refine ⟨δ, t₀, hδ, ht₀, hCompactTube, ?_⟩
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hTail : ∀ᶠ i in atTop, ∀ j ∈ F,
      (weight (blowup N M p (r i))).real (ball (j : Vec D) (s j)) < (1 + η / 2) * ω * s j ^ N :=
    (eventually_all_finset F).mpr fun j _ => hMass j (s j) (hs j) (half_lt_self_iff.mpr (hs₀ j))
  filter_upwards [hTail] with i hi c hc t ht htt₀
  obtain ⟨j, hj, hjc⟩ := mem_iUnion₂.mp (hTube hc)
  have htR : t ≤ R j := htt₀.trans (hRadius j hj).le
  have hSub : ball c (R j) ⊆ ball (j : Vec D) (s j) := by
    apply ball_subset_ball'
    calc
      R j + dist c j ≤ R j + a * s j := add_le_add_right (mem_ball.mp hjc).le _
      _ = s j := by dsimp [R]; ring
  have hFinite : weight (blowup N M p (r i)) (ball (j : Vec D) (s j)) ≠ ⊤ := by
    rw [weight_blowup_ball N M p (j : Vec D) (s j) (hr i)]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr (hr i)).ne')) measure_ball_lt_top.ne
  have hInflate : (1 + η / 2) * ω * s j ^ N ≤ (1 + η) * ω * (R j) ^ N := calc
    _ = (1 + η / 2) * (ω * s j ^ N) := mul_assoc _ _ _
    _ ≤ coefficient a * (ω * s j ^ N) :=
      mul_le_mul_of_nonneg_right hCoefficient.le
        (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hs j).le N))
    _ = _ := by dsimp [coefficient, R]; rw [mul_pow]; ring
  exact real_ball_lt_of_normalizedMass_monotone_of_subset
    (hM.monotoneOn_normalizedBallMass_blowup p c (hr i)) hFinite hSub ht htR
    ((hi j hj).trans_le hInflate)

/-- A compact regular subset of the model cylinder has a uniform near-unit mass
budget on a closed tube, at every sufficiently small rescaled radius, along
one sequence realizing the model as a tangent. -/
theorem IsMultiplicityOneStationary.exists_tangentSequence_compact_regular_modelCylinder_tubeMass_lt
    {M : VarifoldMeasure (d + n)} (hM : IsMultiplicityOneStationary N M)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {p : Vec (d + n)} (hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M p)
    {K : Set (Vec (d + n))} (hK : IsCompact K) (hRegular : K ⊆ regularSet N (modelCylinder Γ n))
    {η : ℝ} (hη : 0 < η) :
    let W := surfaceVarifold N (modelCylinder Γ n)
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r i)) atTop (𝓝 (∫ q, f q ∂W))) ∧
      ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
        ∀ᶠ i in atTop, ∀ c ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
          (weight (blowup N M p (r i))).real (ball c t) <
            (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * t ^ N := by
  let W := surfaceVarifold N (modelCylinder Γ n)
  let _ : IsLocallyFiniteMeasure (weight W) :=
    (modelCylinder_tangent_weight_locallyFinite_and_sphere_zero hΓ hsphere hTan).1
  obtain ⟨_, r, hr, h0, hV⟩ := hTan
  exact ⟨r, hr, h0, hV, hM.exists_cthickening_eventually_weight_blowup_ball_lt_of_density_one hr hV hK
    (fun _ hz => hasAreaDensity_one_of_mem_regularSet_modelCylinder hΓ hsphere (hRegular hz)) hη⟩

end Schauder.Analyticity
