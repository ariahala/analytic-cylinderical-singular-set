import Schauder.Basic

namespace Schauder

open Filter Set
open scoped Topology

/-- If every interior selector gives the same weighted derivative limit, bounded
weights and vanishing endpoint differences force that limit to be zero. -/
theorem weighted_segment_derivative_limit_zero {ι : Type*} (l : Filter ι) [l.NeBot]
    (U D w : ι → ℝ → ℝ) {K L : ℝ} (hK : 0 ≤ K)
    (hU : ∀ᶠ i in l, ContinuousOn (U i) (Icc 0 1) ∧
      ∀ t ∈ Ioo 0 1, HasDerivAt (U i) (D i t) t)
    (hw : ∀ᶠ i in l, ∀ t ∈ Ioo 0 1, |w i t| ≤ K)
    (hDiff : Tendsto (fun i => U i 1 - U i 0) l (𝓝 0))
    (hLimit : ∀ c : ι → ℝ, (∀ i, c i ∈ Ioo 0 1) →
      Tendsto (fun i => w i (c i) * D i (c i)) l (𝓝 L)) :
    L = 0 := by
  classical
  have hMVT : ∀ᶠ i in l, ∃ t ∈ Ioo (0 : ℝ) 1, D i t = U i 1 - U i 0 := by
    filter_upwards [hU] with i hi
    obtain ⟨t, ht, hDt⟩ :=
      exists_hasDerivAt_eq_slope (U i) (D i) zero_lt_one hi.1 hi.2
    refine ⟨t, ht, ?_⟩
    first
    | simpa only [sub_zero, div_one] using hDt
    | simpa [slope] using hDt
  let c (i : ι) : ℝ :=
    if h : ∃ t ∈ Ioo (0 : ℝ) 1, D i t = U i 1 - U i 0 then
      Classical.choose h
    else 1 / 2
  have hc (i : ι) : c i ∈ Ioo 0 1 := by
    by_cases hi : ∃ t ∈ Ioo (0 : ℝ) 1, D i t = U i 1 - U i 0
    · simpa only [c, dite_eq_left hi] using (Classical.choose_spec hi).1
    · have hHalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by
        constructor <;> norm_num
      simpa only [c, dite_eq_right hi] using hHalf
  have hcEq : ∀ᶠ i in l, D i (c i) = U i 1 - U i 0 := by
    filter_upwards [hMVT] with i hi
    simpa only [c, dite_eq_left hi] using (Classical.choose_spec hi).2
  have hBound : ∀ᶠ i in l, |w i (c i) * D i (c i)| ≤ K * |U i 1 - U i 0| := by
    filter_upwards [hcEq, hw] with i hi hwi
    rw [abs_mul, hi]
    exact mul_le_mul (hwi (c i) (hc i)) le_rfl (abs_nonneg _) hK
  have hAbs : Tendsto (fun i => |U i 1 - U i 0|) l (𝓝 0) := by
    have hAbsAt : ContinuousAt (fun x : ℝ => |x|) 0 := continuous_abs.continuousAt
    have hAbsDiff : Tendsto (fun i => |U i 1 - U i 0|) l (𝓝 (|(0 : ℝ)|)) :=
      hAbsAt.tendsto.comp hDiff
    rwa [abs_zero] at hAbsDiff
  have hKConst : Tendsto (fun _ : ι => K) l (𝓝 K) := tendsto_const_nhds
  have hUpper : Tendsto (fun i => K * |U i 1 - U i 0|) l (𝓝 0) := by
    simpa only [mul_zero] using hKConst.mul hAbs
  have hLower : Tendsto (fun i => -(K * |U i 1 - U i 0|)) l (𝓝 0) := by
    simpa only [neg_zero] using hUpper.neg
  have hZero : Tendsto (fun i => w i (c i) * D i (c i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
      (hBound.mono fun _ hi => (abs_le.mp hi).1)
      (hBound.mono fun _ hi => (abs_le.mp hi).2)
  exact tendsto_nhds_unique (hLimit c hc) hZero

/-- Points selected anywhere along a radially nondecreasing segment of scale
`r` converge to its spine point from within the cylinder. -/
theorem tendsto_scaled_spine_segment {n : ℕ} {R : ℝ} (hR : 0 < R)
    (v : Point n) (hv : 0 ≤ v.1) (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) R)
    (c : ℝ → ℝ) (hc : ∀ r, c r ∈ Icc 0 1) :
    Tendsto (fun r : ℝ => (r, y) + (r * c r) • v) (𝓝[>] (0 : ℝ))
      (nhdsWithin ((0, y) : Point n) (cylinder n R)) := by
  have hrPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hScale : Tendsto (fun r : ℝ => r * c r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
    · filter_upwards [hrPos] with r hr0
      exact mul_nonneg hr0.le (hc r).1
    · filter_upwards [hrPos] with r hr0
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hc r).2 hr0.le
  let p (r : ℝ) : Point n := (r, y) + (r * c r) • v
  have hBase : Tendsto (fun r : ℝ => ((r, y) : Point n)) (𝓝[>] (0 : ℝ))
      (𝓝 ((0, y) : Point n)) :=
    hr.prodMk_nhds tendsto_const_nhds
  have hOffset : Tendsto (fun r : ℝ => (r * c r) • v) (𝓝[>] (0 : ℝ))
      (𝓝 ((0 : ℝ) • v)) :=
    hScale.smul tendsto_const_nhds
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 ((0, y) : Point n)) := by
    simpa only [p, zero_smul, add_zero] using hBase.add hOffset
  have hFst : ContinuousAt (Prod.fst : Point n → ℝ) ((0, y) : Point n) :=
    continuous_fst.continuousAt
  have hSnd : ContinuousAt (Prod.snd : Point n → Vec n) ((0, y) : Point n) :=
    continuous_snd.continuousAt
  have hUpper : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (p r).1 < R :=
    (hFst.tendsto.comp hp).eventually (Iio_mem_nhds hR)
  have hBall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (p r).2 ∈ Metric.ball (0 : Vec n) R :=
    (hSnd.tendsto.comp hp).eventually (Metric.isOpen_ball.mem_nhds hy)
  have hMem : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), p r ∈ cylinder n R := by
    filter_upwards [hrPos, hUpper, hBall] with r hr0 hrR hrBall
    refine ⟨⟨?_, hrR⟩, hrBall⟩
    change 0 < r + (r * c r) * v.1
    exact add_pos_of_pos_of_nonneg hr0 (mul_nonneg (mul_nonneg hr0.le (hc r).1) hv)
  exact tendsto_nhdsWithin_iff.mpr ⟨hp, hMem⟩

end Schauder
