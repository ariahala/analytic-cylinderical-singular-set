import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Recovering chart area from local measure comparisons

Two measures agree on a domain when their masses on every sufficiently small
measurable subset differ by arbitrarily small multiplicative factors. The
domain need not have finite measure. A continuous positive density can be
frozen at the center of each comparison.
-/

namespace Schauder.Analyticity

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} {μ ν : Measure X}

/-- A comparison on local measurable subsets extends to each measurable subset
of the domain by countable measurable disjointification. -/
theorem measure_le_of_local_measurableSet_le
    (h : ∀ p ∈ Ω, ∃ U ∈ 𝓝 p, ∀ S : Set X, MeasurableSet S → S ⊆ U → μ S ≤ ν S)
    {S : Set X} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) : μ S ≤ ν S := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [subset_empty_iff.mp hSΩ]
  let _ : Nonempty Ω := hΩ.to_subtype
  have hex (p : Ω) : ∃ V : Set X, IsOpen V ∧ p.val ∈ V ∧
      ∀ T : Set X, MeasurableSet T → T ⊆ V → μ T ≤ ν T := by
    obtain ⟨U, hU, hcmp⟩ := h p p.property
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hVo, hpV, fun T hT hTV => hcmp T hT (hTV.trans hVU)⟩
  choose V hVo hVmem hcmp using hex
  have hcov : Ω ⊆ ⋃ p : Ω, V p := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hVmem ⟨x,hx⟩⟩
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover V hVo hcov
  let T (i : ℕ) := S ∩ V (f i)
  have hT (i : ℕ) : MeasurableSet (disjointed T i) :=
    MeasurableSet.disjointed (fun j => hS.inter (hVo (f j)).measurableSet) i
  have hUnion : ⋃ i, disjointed T i = S := by
    rw [iUnion_disjointed]
    exact (inter_iUnion ..).symm.trans (inter_eq_left.mpr (hSΩ.trans hf))
  have hpart (i : ℕ) : μ (disjointed T i) ≤ ν (disjointed T i) :=
    hcmp (f i) _ (hT i) ((disjointed_subset T i).trans inter_subset_right)
  calc μ S = ∑' i, μ (disjointed T i) := hUnion ▸ measure_iUnion (disjoint_disjointed T) hT
       _ ≤ ∑' i, ν (disjointed T i) := tsum_le_tsum hpart
       _ = ν S := hUnion ▸ (measure_iUnion (disjoint_disjointed T) hT).symm

private theorem ennreal_le_of_forall_one_lt_ofReal_mul {a b : ℝ≥0∞}
    (h : ∀ t : ℝ, 1 < t → a ≤ ENNReal.ofReal t * b) : a ≤ b := by
  have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal t * b) 1 := by
    apply (ENNReal.continuousAt_mul_const (Or.inr (by simp : ENNReal.ofReal 1 ≠ 0))).comp
    exact ENNReal.continuous_ofReal.continuousAt
  have hlim := hc.continuousWithinAt (s := Ioi 1)
  change Tendsto _ (𝓝[>] (1 : ℝ)) _ at hlim
  simpa using ge_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin h)

/-- Arbitrarily sharp, two-sided local comparisons give equality of restricted
measures, including when one of the test sets has infinite measure. -/
theorem restrict_eq_of_local_measureComparison (hΩ : MeasurableSet Ω)
    (h : ∀ p ∈ Ω, ∀ t : ℝ, 1 < t → ∃ U ∈ 𝓝 p,
      ∀ S : Set X, MeasurableSet S → S ⊆ U →
        μ S ≤ ENNReal.ofReal t * ν S ∧ ν S ≤ ENNReal.ofReal t * μ S) :
    μ.restrict Ω = ν.restrict Ω := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  apply le_antisymm <;> apply ennreal_le_of_forall_one_lt_ofReal_mul <;> intro t ht
  · change μ (S ∩ Ω) ≤ (ENNReal.ofReal t • ν) (S ∩ Ω)
    apply measure_le_of_local_measurableSet_le (Ω := Ω) _ (hS.inter hΩ) inter_subset_right
    intro p hp
    obtain ⟨U, hU, hcmp⟩ := h p hp t ht
    exact ⟨U, hU, fun T hT hTU => (hcmp T hT hTU).1⟩
  · change ν (S ∩ Ω) ≤ (ENNReal.ofReal t • μ) (S ∩ Ω)
    apply measure_le_of_local_measurableSet_le (Ω := Ω) _ (hS.inter hΩ) inter_subset_right
    intro p hp
    obtain ⟨U, hU, hcmp⟩ := h p hp t ht
    exact ⟨U, hU, fun T hT hTU => (hcmp T hT hTU).2⟩

omit [SecondCountableTopology X] [OpensMeasurableSpace X] in
/-- A positive continuous density differs multiplicatively from its value at
the center by any factor greater than one on some neighborhood. The reference
measure is arbitrary. -/
theorem exists_local_withDensity_frozenComparison (ν : Measure X) {J : X → ℝ} {p : X}
    (hJ : ContinuousAt J p) (hp : 0 < J p) {t : ℝ} (ht : 1 < t) :
    ∃ U ∈ 𝓝 p, ∀ S : Set X, MeasurableSet S → S ⊆ U →
      ν.withDensity (fun z => ENNReal.ofReal (J z)) S ≤
        ENNReal.ofReal t * (ENNReal.ofReal (J p) * ν S) ∧
      ENNReal.ofReal (J p) * ν S ≤
        ENNReal.ofReal t * ν.withDensity (fun z => ENNReal.ofReal (J z)) S := by
  have hlt : J p < t * J p := lt_mul_of_one_lt_left hp ht
  have hU : ∀ᶠ x in 𝓝 p, J x < t * J p ∧ J p < t * J x :=
    (hJ.eventually_lt_const hlt).and ((continuousAt_const.mul hJ).eventually_const_lt hlt)
  refine ⟨_, hU, ?_⟩
  intro S hS hSU
  rw [withDensity_apply _ hS]
  constructor
  · rw [← mul_assoc, ← setLIntegral_const]
    apply setLIntegral_mono' hS
    intro z hz
    rw [← ENNReal.ofReal_mul (zero_le_one.trans ht.le)]
    exact ENNReal.ofReal_le_ofReal (hSU hz).1.le
  · rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hS
    intro z hz
    rw [← ENNReal.ofReal_mul (zero_le_one.trans ht.le)]
    exact ENNReal.ofReal_le_ofReal (hSU hz).2.le

/-- A geometric comparison with the constant density frozen at each point
identifies the restricted measure with the continuous density measure. -/
theorem restrict_eq_withDensity_of_local_frozenComparison {J : X → ℝ}
    (hΩ : IsOpen Ω) (hJ : ContinuousOn J Ω) (hpos : ∀ p ∈ Ω, 0 < J p)
    (h : ∀ p ∈ Ω, ∀ t : ℝ, 1 < t → ∃ U ∈ 𝓝 p,
      ∀ S : Set X, MeasurableSet S → S ⊆ U →
        μ S ≤ ENNReal.ofReal t * (ENNReal.ofReal (J p) * ν S) ∧
        ENNReal.ofReal (J p) * ν S ≤ ENNReal.ofReal t * μ S) :
    μ.restrict Ω = (ν.withDensity (fun p => ENNReal.ofReal (J p))).restrict Ω := by
  apply restrict_eq_of_local_measureComparison hΩ.measurableSet
  intro p hp t ht
  let c := Real.sqrt t
  have hc : 1 < c := by simpa [c] using Real.sqrt_lt_sqrt (zero_le_one) ht
  have hcc : ENNReal.ofReal c * ENNReal.ofReal c = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hc.le)]
    exact congrArg ENNReal.ofReal (Real.mul_self_sqrt (zero_le_one.trans ht.le))
  obtain ⟨U,hU,hμ⟩ := h p hp c hc
  obtain ⟨V,hV,hν⟩ := exists_local_withDensity_frozenComparison ν
    ((hJ p hp).continuousAt (hΩ.mem_nhds hp)) (hpos p hp) hc
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  intro S hS hSUV
  have hgeom := hμ S hS (hSUV.trans inter_subset_left)
  have hdens := hν S hS (hSUV.trans inter_subset_right)
  constructor
  · calc μ S ≤ _ := hgeom.1
         _ ≤ _ := mul_le_mul_right hdens.2 _
         _ = _ := by rw [← mul_assoc, hcc]
  · calc _ ≤ _ := hdens.1
         _ ≤ _ := mul_le_mul_right hgeom.2 _
         _ = _ := by rw [← mul_assoc, hcc]

/-- The chartwise distortion factor can be a fixed power of any real
nonnegative Lipschitz constant greater than one. This includes dimension zero. -/
theorem restrict_eq_withDensity_of_local_frozenComparison_pow (N : ℕ) {J : X → ℝ}
    (hΩ : IsOpen Ω) (hJ : ContinuousOn J Ω) (hpos : ∀ p ∈ Ω, 0 < J p)
    (h : ∀ p ∈ Ω, ∀ c : ℝ≥0, 1 < c → ∃ U ∈ 𝓝 p,
      ∀ S : Set X, MeasurableSet S → S ⊆ U →
        μ S ≤ (c : ℝ≥0∞)^N * (ENNReal.ofReal (J p) * ν S) ∧
        ENNReal.ofReal (J p) * ν S ≤ (c : ℝ≥0∞)^N * μ S) :
    μ.restrict Ω = (ν.withDensity (fun p => ENNReal.ofReal (J p))).restrict Ω := by
  apply restrict_eq_withDensity_of_local_frozenComparison hΩ hJ hpos
  intro p hp t ht
  have hpow : ContinuousAt (fun x : ℝ => x^N) 1 := continuousAt_id.pow _
  have H : ∀ᶠ x in 𝓝[>] (1 : ℝ), x^N < t :=
    (hpow.eventually_lt_const (by simpa using ht)).filter_mono nhdsWithin_le_nhds
  have H' : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨a,ha,hpow'⟩ := (H'.and H).exists
  let c : ℝ≥0 := ⟨a, zero_le_one.trans ha.le⟩
  have hc : 1 < c := ha
  have hcoeff : (c : ℝ≥0∞)^N ≤ ENNReal.ofReal t := by
    calc (c : ℝ≥0∞)^N = ENNReal.ofReal (a^N) := by
           rw [ENNReal.ofReal_pow (zero_le_one.trans ha.le)]
           exact congrArg (fun b : ℝ≥0∞ => b^N) (ENNReal.ofReal_coe_nnreal (p := c)).symm
         _ ≤ _ := ENNReal.ofReal_le_ofReal hpow'.le
  obtain ⟨U,hU,hcmp⟩ := h p hp c hc
  refine ⟨U,hU,fun S hS hSU => ?_⟩
  obtain ⟨hle,hge⟩ := hcmp S hS hSU
  exact ⟨hle.trans (mul_le_mul_left hcoeff _), hge.trans (mul_le_mul_left hcoeff _)⟩

end Schauder.Analyticity
