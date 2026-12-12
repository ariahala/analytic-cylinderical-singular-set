import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Vague sequential compactness using a positive damping function -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_subseq_tendsto_finiteMeasure_of_mass_tail
    (ν : ℕ → FiniteMeasure X) (C : ℝ≥0) (hMass : ∀ i, (ν i).mass ≤ C)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop (𝓝 0)) (hTail : ∀ i n, ν i (K n)ᶜ ≤ u n) :
    ∃ (m : ℕ → ℕ) (L : FiniteMeasure X), StrictMono m ∧ Tendsto (ν ∘ m) atTop (𝓝 L) := by
  obtain ⟨A, _, a, ha, hA⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).isSeqCompact
      (x := fun i => (ν i).mass) (fun i => ⟨by positivity, hMass i⟩)
  by_cases hZero : A = 0
  · exact ⟨a, 0, ha, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (hZero ▸ hA)⟩
  · let B := A / 2
    have hB : 0 < B := div_pos (pos_iff_ne_zero.mpr hZero) (by norm_num)
    have hBLt : B < A := NNReal.half_lt_self hZero
    let P (i : ℕ) := (ν (a i)).normalize
    let v (n : ℕ) := B⁻¹ * u n
    have hv : Tendsto v atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := B⁻¹)).mul hu
    let S : Set (ProbabilityMeasure X) := {Q | ∀ n, Q (K n)ᶜ ≤ v n}
    have hCompact : IsCompact S :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hv hK (Or.inl inferInstance)
    have hEventually : ∀ᶠ i in atTop, P i ∈ S := by
      filter_upwards [hA.eventually (Ioi_mem_nhds hBLt)] with i hi
      have hm : B < (ν (a i)).mass := hi
      have hNonzero : ν (a i) ≠ 0 := (ν (a i)).mass_ne_zero_iff.mp (hB.trans hm).ne'
      intro n
      change (ν (a i)).normalize (K n)ᶜ ≤ B⁻¹ * u n
      rw [FiniteMeasure.normalize_eq_of_ne_zero _ hNonzero]
      exact mul_le_mul' (inv_anti₀ hB hm.le) (hTail _ _)
    obtain ⟨Q, _, b, hb, hQ⟩ := hCompact.isSeqCompact.subseq_of_frequently_in hEventually.frequently
    refine ⟨a ∘ b, A • Q.toFiniteMeasure, ha.comp hb, ?_⟩
    have hMassLimit := hA.comp hb.tendsto_atTop
    have hProbLimit := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hQ
    rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
    intro f
    have hTestLimit := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hProbLimit f
    simpa only [Function.comp_def, P, FiniteMeasure.smul_testAgainstNN_apply, smul_eq_mul,
      ← FiniteMeasure.testAgainstNN_eq_mass_mul] using hMassLimit.mul hTestLimit

/-- A common positive continuous damping that gives bounded finite masses and
uniform compact tails to a sequence of measures gives a locally finite vague
limit along a subsequence of the original measures. -/
theorem exists_subseq_vague_limit_of_withDensity_mass_tail
    (μ : ℕ → Measure X) (w : X → ℝ) (hw : Continuous w) (hPos : ∀ x, 0 < w x)
    (C : ℝ≥0) (hMass : ∀ i, ((μ i).withDensity (fun x => ENNReal.ofReal (w x))) univ ≤ C)
    {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop (𝓝 0))
    (hTail : ∀ i n, ((μ i).withDensity (fun x => ENNReal.ofReal (w x))) (K n)ᶜ ≤ u n) :
    ∃ (m : ℕ → ℕ) (W : Measure X), StrictMono m ∧ IsLocallyFiniteMeasure W ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ x, f x ∂μ (m i)) atTop (𝓝 (∫ x, f x ∂W)) := by
  let d (x : X) := ENNReal.ofReal (w x)
  let e (x : X) := ENNReal.ofReal ((w x)⁻¹)
  let ν (i : ℕ) : FiniteMeasure X :=
    ⟨(μ i).withDensity d, ⟨(hMass i).trans_lt ENNReal.coe_lt_top⟩⟩
  have hνMass (i : ℕ) : (ν i).mass ≤ C := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hMass i
  have hνTail (i n : ℕ) : ν i (K n)ᶜ ≤ u n := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact hTail i n
  obtain ⟨m, L, hm, hL⟩ := exists_subseq_tendsto_finiteMeasure_of_mass_tail ν C hνMass hK hu hνTail
  have hInv : Continuous (fun x => (w x)⁻¹) := hw.inv₀ (fun x => (hPos x).ne')
  let W := (L : Measure X).withDensity e
  have hW : IsLocallyFiniteMeasure W :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := (L : Measure X)) hInv
  refine ⟨m, W, hm, hW, ?_⟩
  have hD : Measurable d := hw.measurable.ennreal_ofReal
  have hE : Measurable e := hInv.measurable.ennreal_ofReal
  have hInverse (i : ℕ) : (ν i : Measure X).withDensity e = μ i := by
    have hEq : e = fun x => (d x)⁻¹ := funext fun x => ENNReal.ofReal_inv_of_pos (hPos x)
    change ((μ i).withDensity d).withDensity e = μ i
    rw [hEq]
    exact withDensity_inv_same hD
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hPos x)).ne')
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  intro f hf hfCompact
  let g (x : X) := (w x)⁻¹ * f x
  have hg : Continuous g := hInv.mul hf
  have hgCompact : HasCompactSupport g := hfCompact.mul_left (f := fun x => (w x)⁻¹)
  let G : C_c(X, ℝ) := ⟨⟨g, hg⟩, hgCompact⟩
  have hIntegral (Λ : Measure X) : (∫ x, f x ∂Λ.withDensity e) = ∫ x, g x ∂Λ := by
    rw [integral_withDensity_eq_integral_toReal_smul hE (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [e, ENNReal.toReal_ofReal (inv_nonneg.mpr (hPos x).le), smul_eq_mul, g]
  have hRewrite (i : ℕ) : (∫ x, f x ∂μ i) = ∫ x, g x ∂(ν i : Measure X) := by
    rw [← hInverse i, hIntegral]
  have hTest := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hL G.toBoundedContinuousFunction
  change Tendsto (fun i => ∫ x, g x ∂(ν (m i) : Measure X)) atTop (𝓝 (∫ x, g x ∂(L : Measure X))) at hTest
  simpa only [hRewrite, W, hIntegral] using hTest

/-- The compact-tail criterion stated with an arbitrary positive tail tolerance
and a finite extended-real mass cap. -/
theorem exists_subseq_vague_limit_of_withDensity_lt_top_and_uniform_compact_tails
    (μ : ℕ → Measure X) (w : X → ℝ) (hw : Continuous w) (hPos : ∀ x, 0 < w x)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hMass : ∀ i, ((μ i).withDensity (fun x => ENNReal.ofReal (w x))) univ ≤ C)
    (hTails : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ i, ((μ i).withDensity (fun x => ENNReal.ofReal (w x))) Kᶜ ≤ ε) :
    ∃ (m : ℕ → ℕ) (W : Measure X), StrictMono m ∧ IsLocallyFiniteMeasure W ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ x, f x ∂μ (m i)) atTop (𝓝 (∫ x, f x ∂W)) := by
  let u (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hPosU (n : ℕ) : 0 < u n := inv_pos.mpr (by positivity)
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [u, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  choose K hK hTail using fun n => hTails (u n) (ENNReal.coe_pos.mpr (hPosU n))
  exact exists_subseq_vague_limit_of_withDensity_mass_tail μ w hw hPos C.toNNReal
    (fun i => by simpa only [ENNReal.coe_toNNReal hC.ne] using hMass i) hK hu
    (fun i n => hTail n i)

end Schauder.Analyticity
