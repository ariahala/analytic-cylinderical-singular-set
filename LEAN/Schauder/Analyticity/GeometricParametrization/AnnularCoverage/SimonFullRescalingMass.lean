import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonCompactRegularTubeMass
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Full convergence and mass bounds at a fixed blow-up center -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M W : VarifoldMeasure D} {p : Vec D}

/-- A unique tangent is the full vague limit at a fixed center provided every
positive vanishing sequence of radii has a vaguely convergent subsequence. -/
theorem tendsto_integral_blowup_of_tangents_eq_singleton_of_subseq
    (hUnique : tangents N M p = {W})
    (hPre : ∀ s : ℕ → ℝ, (∀ i, 0 < s i) → Tendsto s atTop (𝓝 0) →
      ∃ (m : ℕ → ℕ) (V : VarifoldMeasure D), StrictMono m ∧ IsLocallyFiniteMeasure V ∧
        ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun i => ∫ q, f q ∂blowup N M p (s (m i))) atTop (𝓝 (∫ q, f q ∂V))) :
    ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun ρ => ∫ q, f q ∂blowup N M p ρ) (𝓝[>] 0) (𝓝 (∫ q, f q ∂W)) := by
  intro f hf hfCompact
  apply tendsto_of_subseq_tendsto
  intro r hr
  have hEventually : ∀ᶠ i in atTop, 0 < r i := hr.eventually self_mem_nhdsWithin
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hEventually
  let s (i : ℕ) := r (i + i₀)
  have hShift : Tendsto (fun i : ℕ => i + i₀) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i i₀) tendsto_id
  have hs (i : ℕ) : 0 < s i := hi₀ _ (Nat.le_add_left _ _)
  have hs₀ : Tendsto s atTop (𝓝 0) := ((tendsto_nhdsWithin_iff.mp hr).1).comp hShift
  obtain ⟨m, V, hm, hFin, hV⟩ := hPre s hs hs₀
  have hTan : V ∈ tangents N M p :=
    ⟨hFin, s ∘ m, fun i => hs (m i), hs₀.comp hm.tendsto_atTop, hV⟩
  rw [hUnique] at hTan
  have hEq : V = W := mem_singleton_iff.mp hTan
  subst V
  exact ⟨fun i => m i + i₀, hV f hf hfCompact⟩

/-- Full vague convergence gives a uniform near-unit mass budget on a compact
closed tube of density-one points for every sufficiently small positive
blow-up scale at the fixed center `p`. -/
theorem IsMultiplicityOneStationary.exists_cthickening_eventually_weight_blowup_ball_lt_of_full_vague_limit
    (hM : IsMultiplicityOneStationary N M) [IsLocallyFiniteMeasure (weight W)]
    (hV : ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun ρ => ∫ q, f q ∂blowup N M p ρ) (𝓝[>] 0) (𝓝 (∫ q, f q ∂W)))
    {K : Set (Vec D)} (hK : IsCompact K) (hOne : ∀ z ∈ K, HasAreaDensity N (weight W) z 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ c ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (weight (blowup N M p ρ)).real (ball c t) <
          (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * t ^ N := by
  let good (δ t₀ ρ : ℝ) : Prop := ∀ c ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
    (weight (blowup N M p ρ)).real (ball c t) <
      (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * t ^ N
  change ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, good δ t₀ ρ
  by_contra hNo
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (by positivity)
  have hBad (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < a n ∧ ¬ good (a n) (a n) ρ := by
    have hCompact : IsCompact (cthickening (a n) K) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
    have hFail : ¬ (∀ᶠ ρ : ℝ in 𝓝[>] 0, good (a n) (a n) ρ) := fun h =>
      hNo ⟨a n, a n, ha n, ha n, hCompact, h⟩
    have hFreq : ∃ᶠ ρ : ℝ in 𝓝[>] 0, ¬ good (a n) (a n) ρ := not_eventually.mp hFail
    obtain ⟨ρ, hBad, hρ⟩ := (hFreq.and_eventually (Ioo_mem_nhdsGT (ha n))).exists
    exact ⟨ρ, hρ.1, hρ.2, hBad⟩
  choose r hr hBelow hFail using hBad
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hr₀ : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun i => (hr i).le) (fun i => (hBelow i).le) ha₀
  have hRight : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall hr⟩
  obtain ⟨δ, t₀, hδ, ht₀, _, hMass⟩ :=
    hM.exists_cthickening_eventually_weight_blowup_ball_lt_of_density_one hr
      (fun f hf hfCompact => (hV f hf hfCompact).comp hRight) hK hOne hη
  have hEventuallyδ : ∀ᶠ i in atTop, a i < δ := ha₀.eventually (Iio_mem_nhds hδ)
  have hEventuallyt : ∀ᶠ i in atTop, a i < t₀ := ha₀.eventually (Iio_mem_nhds ht₀)
  obtain ⟨i, hi, hδi, hti⟩ := (hMass.and (hEventuallyδ.and hEventuallyt)).exists
  apply hFail i
  intro c hc t ht htt
  exact hi c (cthickening_mono hδi.le K hc) t ht (htt.trans hti.le)

end Schauder.Analyticity
