import Schauder.PDE.Interior.InteriorSchauderCutoffGeometry
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

/-- The scalar source in the cutoff weak identity is supported on the cutoff,
integrable, and bounded independently of the target dimension. -/
theorem scalarCutoffSource_data
    {n m : ℕ} {χ : Vec n → ℝ} {u₀ : Vec n → Vec m}
    {A : Fin n → Vec n → Vec m} {Bu Ba D₁ D₂ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (_hχc : HasCompactSupport χ) :
    let Ω := Metric.ball (0 : Vec n) 1
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let d (i : Fin n) (x : Vec n) := fderiv ℝ χ x (e i)
    let L (x : Vec n) := ∑ i : Fin n, fderiv ℝ (d i) x (e i)
    let S (x : Vec n) := -(∑ i : Fin n, d i x • A i x) - L x • u₀ x
    tsupport χ ⊆ Ω →
    AEStronglyMeasurable u₀ (volume.restrict Ω) →
    (∀ x ∈ Ω, ‖u₀ x‖ ≤ Bu) →
    (∀ i, ContinuousOn (A i) Ω) →
    (∀ i, ∀ x ∈ Ω, ‖A i x‖ ≤ Ba) →
    0 ≤ D₁ → 0 ≤ D₂ →
    (∀ i, ∀ x ∈ Ω, ‖d i x‖ ≤ D₁) →
    (∀ x ∈ Ω, ‖L x‖ ≤ D₂) →
    tsupport S ⊆ tsupport χ ∧ Integrable S volume ∧
      ∀ x, ‖S x‖ ≤ (n : ℝ) * D₁ * Ba + D₂ * Bu := by
  intro Ω e d L S hχΩ hu huBound hAcont hABound hD₁ hD₂ hdBound hLBound
  have hχzero (x : Vec n) (hx : x ∉ tsupport χ) : χ x = 0 := by
    by_contra hn
    exact hx (subset_closure (show x ∈ Function.support χ from hn))
  have hderivZero {f : Vec n → ℝ}
      (hf : ∀ x ∉ tsupport χ, f x = 0) (x : Vec n) (hx : x ∉ tsupport χ) :
      fderiv ℝ f x = 0 := by
    have he : f =ᶠ[𝓝 x] (fun _ : Vec n => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (tsupport χ)ᶜ from hx)] with y hy
      exact hf y hy
    rw [he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hdzero (i : Fin n) (x : Vec n) (hx : x ∉ tsupport χ) : d i x = 0 := by
    simp only [d, hderivZero hχzero x hx, ContinuousLinearMap.zero_apply]
  have hLzero (x : Vec n) (hx : x ∉ tsupport χ) : L x = 0 := by
    simp only [L, hderivZero (hdzero _) x hx, ContinuousLinearMap.zero_apply,
      Finset.sum_const_zero]
  have hSzero (x : Vec n) (hx : x ∉ tsupport χ) : S x = 0 := by
    simp only [S, hdzero _ x hx, hLzero x hx, zero_smul, Finset.sum_const_zero,
      neg_zero, sub_zero]
  have hsupport : tsupport S ⊆ tsupport χ := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (hSzero x hn)

  have hboundOn (x : Vec n) (hx : x ∈ Ω) :
      ‖S x‖ ≤ (n : ℝ) * D₁ * Ba + D₂ * Bu := by
    have hfluxBound : ‖∑ i : Fin n, d i x • A i x‖ ≤ (n : ℝ) * D₁ * Ba := by
      calc
        ‖∑ i : Fin n, d i x • A i x‖ ≤ ∑ i : Fin n, ‖d i x • A i x‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, D₁ * Ba := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (hdBound i x hx) (hABound i x hx) (norm_nonneg _) hD₁
        _ = (n : ℝ) * D₁ * Ba := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc]
    have hsecondBound : ‖L x • u₀ x‖ ≤ D₂ * Bu := by
      rw [norm_smul]
      exact mul_le_mul (hLBound x hx) (huBound x hx) (norm_nonneg _) hD₂
    calc
      ‖S x‖ ≤ ‖-(∑ i : Fin n, d i x • A i x)‖ + ‖L x • u₀ x‖ :=
        norm_sub_le _ _
      _ ≤ (n : ℝ) * D₁ * Ba + D₂ * Bu := by
        rw [norm_neg]
        exact add_le_add hfluxBound hsecondBound
  have hbound (x : Vec n) : ‖S x‖ ≤ (n : ℝ) * D₁ * Ba + D₂ * Bu := by
    by_cases hx : x ∈ Ω
    · exact hboundOn x hx
    · have h0 : (0 : Vec n) ∈ Ω := Metric.mem_ball_self (by norm_num)
      rw [hSzero x (fun h => hx (hχΩ h)), norm_zero]
      exact (norm_nonneg (S 0)).trans (hboundOn 0 h0)

  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by decide)
  have hd₁ (i : Fin n) : ContDiff ℝ 1 (d i) :=
    (hχ₂.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hLcont : Continuous L := by
    change Continuous (fun x : Vec n => ∑ i : Fin n, fderiv ℝ (d i) x (e i))
    apply continuous_finsetSum
    intro i _
    have hi : ContDiff ℝ 0 (fun x : Vec n => fderiv ℝ (d i) x (e i)) :=
      ((hd₁ i).fderiv_right (by norm_num)).clm_apply contDiff_const
    exact hi.continuous
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  let μ : Measure (Vec n) := volume.restrict Ω
  have hterm (i : Fin n) : AEStronglyMeasurable (fun x => d i x • A i x) μ :=
    (hd₁ i).continuous.aestronglyMeasurable.smul ((hAcont i).aestronglyMeasurable hΩ)
  have hsumMeas (s : Finset (Fin n)) :
      AEStronglyMeasurable (fun x => ∑ i ∈ s, d i x • A i x) μ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (aestronglyMeasurable_const :
            AEStronglyMeasurable (fun _ : Vec n => (0 : Vec m)) μ)
    | insert i s hi ih =>
        have hInsert :
            (fun x => ∑ j ∈ insert i s, d j x • A j x) =
              (fun x => d i x • A i x) + (fun x => ∑ j ∈ s, d j x • A j x) := by
          funext x
          change (∑ j ∈ insert i s, d j x • A j x) =
            d i x • A i x + ∑ j ∈ s, d j x • A j x
          exact Finset.sum_insert hi
        rw [hInsert]
        exact (hterm i).add ih
  have hSmeas : AEStronglyMeasurable S μ :=
    (hsumMeas Finset.univ).neg.sub (hLcont.aestronglyMeasurable.smul hu)
  have hfinite : volume Ω < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      ((isCompact_closedBall (0 : Vec n) 1).measure_lt_top (μ := volume))
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict Ω) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hfinite⟩
  have hSrestrict : Integrable S μ := by
    have hconst : Integrable (fun _ : Vec n => (n : ℝ) * D₁ * Ba + D₂ * Bu) μ :=
      integrable_const _
    exact hconst.mono' hSmeas (Eventually.of_forall hbound)
  have hindicator : Ω.indicator S = S := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hSzero x (fun h => hx (hχΩ h))]
  have hSintegrable : Integrable (Ω.indicator S) volume :=
    (integrable_indicator_iff hΩ).2 hSrestrict
  rw [hindicator] at hSintegrable
  exact ⟨hsupport, hSintegrable, hbound⟩

end Schauder
