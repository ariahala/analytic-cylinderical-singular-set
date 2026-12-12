import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Schauder.PDE.Interior.InteriorZeroExtensionTests
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity
import Schauder.PDE.Interior.InteriorCutoffSplitRepresentative

namespace Schauder

open MeasureTheory Set Filter
open scoped BigOperators ContDiff NNReal

/-- The localized weak data give the split unit-time heat representative on the interior ball. -/
theorem exists_ae_interior_split_reconstruction_of_unitBall_weakData
    (n : ℕ) (α : ℝ≥0) (_hn : 1 ≤ n) (hα : 0 < α) (_hα₁ : α < 1)
    (m : ℕ) (u : Vec n → Vec m) (A : Fin n → Vec n → Vec m) (Bu Ba K : ℝ≥0) :
    let Ω : Set (Vec n) := Metric.ball 0 1
    let Ω' : Set (Vec n) := Metric.ball 0 (3 / 4)
    AEStronglyMeasurable u (volume.restrict Ω) →
    (∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ (Bu : ℝ)) →
    (∀ i, HolderOnWith K α (A i) Ω) →
    (∀ i x, x ∈ Ω → ‖A i x‖ ≤ (Ba : ℝ)) →
    (∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      (∫ x in Ω, (∑ i : Fin n,
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
        -∑ i : Fin n, ∫ x in Ω, fderiv ℝ φ x (e i) • A i x) →
    ∀ η : Vec n → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ x ∈ Ω', η x = 1) →
    let A₀ (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let d (i : Fin n) (x : Vec n) := fderiv ℝ η x (e i)
    ∃ U : Vec n → Vec m, StronglyMeasurable U ∧ Integrable U ∧
      U =ᵐ[volume.restrict Ω] u ∧ (∀ x ∉ Ω, U x = 0) ∧
      (∀ x, ‖U x‖ ≤ (Bu : ℝ)) ∧ UnitBallWeakDivergence U A ∧
      let w (x : Vec n) := η x • U x
      let Fh (i : Fin n) (x : Vec n) := η x • A₀ i x
      let Fr (i : Fin n) (x : Vec n) := (2 * d i x) • U x
      let S (x : Vec n) :=
        -(∑ i : Fin n, d i x • A₀ i x) -
          (∑ i : Fin n, fderiv ℝ (fderiv ℝ η) x (e i) (e i)) • U x
      (fun x : Vec n =>
        (∫ y, heatKernel 1 (x - y) • w y) -
          (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)) -
          (∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1,
            ∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • Fr i y) -
          (∫ s in Ioc (0 : ℝ) 1, (2 * s) •
            (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) • Fh i y)))
        =ᵐ[volume.restrict Ω'] u := by
  intro Ω Ω' hu hb hHold hA htest η hη hηc hηΩ hηone A₀ e d
  have hweak : UnitBallWeakDivergence u A := by
    unfold UnitBallWeakDivergence
    exact htest
  obtain ⟨U, hUm, hUi, he, hU₀, hUb, hUw⟩ :=
    exists_bounded_unitBall_weakDivergence_representative u A Bu hu hb hweak
  refine ⟨U, hUm, hUi, he, hU₀, hUb, hUw, ?_⟩
  intro w Fh Fr S
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hclosed : volume (Metric.closedBall (0 : Vec n) 1) < ⊤ := by
    apply IsCompact.measure_lt_top
    exact isCompact_closedBall _ _
  have hvol : volume Ω < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt hclosed
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hvol⟩
  have hAi (i : Fin n) : Integrable (A₀ i) := by
    change Integrable (Ω.indicator (A i))
    apply (integrable_indicator_iff hΩ).2
    have hc : ContinuousOn (A i) Ω := by
      first
      | exact (hHold i).continuousOn (ne_of_gt hα)
      | exact (hHold i).continuousOn hα
    refine (integrable_const (μ := volume.restrict Ω) (Ba : ℝ)).mono'
      (hc.aestronglyMeasurable hΩ) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hΩ] with x hx
    exact hA i x hx
  have hA₀ (i : Fin n) (x : Vec n) : ‖A₀ i x‖ ≤ (Ba : ℝ) := by
    change ‖Ω.indicator (A i) x‖ ≤ _
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact hA i x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact Ba.coe_nonneg
  have boundedCutoff {f : Vec n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      ∃ b : ℝ≥0, ∀ x, ‖f x‖ ≤ (b : ℝ) := by
    obtain ⟨r, hr⟩ :=
      (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (hfc.image hf).isBounded
    refine ⟨⟨max r 0, le_max_right _ _⟩, fun x => ?_⟩
    change ‖f x‖ ≤ max r 0
    by_cases hx : x ∈ tsupport f
    · have hmem := hr (mem_image_of_mem f hx)
      have hlt : ‖f x‖ < r := by
        simpa only [Metric.mem_ball, dist_zero_right] using hmem
      exact hlt.le.trans (le_max_left _ _)
    · have hz : f x = 0 := by
        by_contra hn
        exact hx (subset_closure (show x ∈ Function.support f from hn))
      simpa only [hz, norm_zero] using (le_max_right r (0 : ℝ))
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by decide)
  have hd (i : Fin n) : Continuous (d i) := by
    have hgrad : ContDiff ℝ 1 (fderiv ℝ η) := hη₂.fderiv_right (by norm_num)
    exact (hgrad.clm_apply contDiff_const : ContDiff ℝ 1 (d i)).continuous
  obtain ⟨b, hbη⟩ := boundedCutoff hη.continuous hηc
  have hbc (i : Fin n) : ∃ c : ℝ≥0, ∀ x, ‖2 * d i x‖ ≤ (c : ℝ) :=
    boundedCutoff (continuous_const.mul (hd i)) (hηc.fderiv_apply ℝ (e i)).mul_left
  choose c hc using hbc
  let C : ℝ≥0 := ∑ i : Fin n, c i
  have hFm (i : Fin n) : AEStronglyMeasurable (Fh i) volume :=
    hη.continuous.aestronglyMeasurable.smul (hAi i).aestronglyMeasurable
  have hRm (i : Fin n) : AEStronglyMeasurable (Fr i) volume :=
    (continuous_const.mul (hd i)).aestronglyMeasurable.smul hUm.aestronglyMeasurable
  have hFb (i : Fin n) : ∀ᵐ x ∂volume, ‖Fh i x‖ ≤ (↑(b * Ba) : ℝ) :=
    Eventually.of_forall fun x => by
      change ‖η x • A₀ i x‖ ≤ (b : ℝ) * (Ba : ℝ)
      rw [norm_smul]
      exact mul_le_mul (hbη x) (hA₀ i x) (norm_nonneg _) b.coe_nonneg
  have hRb (i : Fin n) : ∀ᵐ x ∂volume, ‖Fr i x‖ ≤ (↑(C * Bu) : ℝ) :=
    Eventually.of_forall fun x => by
      have hi : c i ≤ C := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
      change ‖(2 * d i x) • U x‖ ≤ (C : ℝ) * (Bu : ℝ)
      rw [norm_smul]
      exact mul_le_mul ((hc i x).trans (show (c i : ℝ) ≤ (C : ℝ) from hi))
        (hUb x) (norm_nonneg _) C.coe_nonneg
  exact ae_eq_interiorCutoff_split_heat_reconstruction hUi hUw Bu Ba hUb η hη hηc
    Fh Fr (b * Ba) (C * Bu) hFm hRm hFb hRb hU₀ he hA hAi hηΩ hηone (fun _ _ => rfl)

end Schauder
