import Schauder.PDE.Interior.InteriorCutoffHeatReconstruction
import Schauder.PDE.Interior.InteriorZeroExtensionTests
import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Schauder.PDE.Heat.Representation.HeatReconstructionFluxSplit

namespace Schauder

open MeasureTheory Set Filter
open scoped BigOperators ContDiff NNReal

/-- The split cutoff heat reconstruction represents the original solution on the
interior ball. -/
theorem ae_eq_interiorCutoff_split_heat_reconstruction
    {n m : ℕ} {u w : Vec n → Vec m} {A : Fin n → Vec n → Vec m}
    (hw : Integrable w) (hweak : UnitBallWeakDivergence w A)
    (BU BA : ℝ≥0) (hW : ∀ x, ‖w x‖ ≤ (BU : ℝ))
    (η : Vec n → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (F R : Fin n → Vec n → Vec m) (B D : ℝ≥0)
    (hF : ∀ i, AEStronglyMeasurable (F i) volume)
    (hR : ∀ i, AEStronglyMeasurable (R i) volume)
    (hB : ∀ i, ∀ᵐ y ∂volume, ‖F i y‖ ≤ (B : ℝ))
    (hD : ∀ i, ∀ᵐ y ∂volume, ‖R i y‖ ≤ (D : ℝ)) :
    let Ω : Set (Vec n) := Metric.ball 0 1
    let Ω' : Set (Vec n) := Metric.ball 0 (3 / 4)
    let A₀ (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
    (∀ x ∉ Ω, w x = 0) →
    w =ᵐ[volume.restrict Ω] u →
    (∀ i x, x ∈ Ω → ‖A i x‖ ≤ (BA : ℝ)) →
    (∀ i, Integrable (A₀ i)) →
    tsupport η ⊆ Ω →
    (∀ x ∈ Ω', η x = 1) →
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let d (i : Fin n) (x : Vec n) := fderiv ℝ η x (e i)
    let lap (x : Vec n) := ∑ i : Fin n, fderiv ℝ (fderiv ℝ η) x (e i) (e i)
    let S (x : Vec n) := -(∑ i : Fin n, d i x • A₀ i x) - lap x • w x
    (∀ i x, η x • A₀ i x + (2 * d i x) • w x = F i x + R i x) →
    (fun x : Vec n =>
      (∫ y, heatKernel 1 (x - y) • (η y • w y)) -
        (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)) -
        (∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1,
          ∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • R i y) -
        (∫ s in Ioc (0 : ℝ) 1, (2 * s) •
          (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) • F i y)))
      =ᵐ[volume.restrict Ω'] u := by
  intro Ω Ω' A₀ hw₀ he hA hAi hηΩ hηone e d lap S hdecomp
  have hzero : Ω.indicator w = w := by
    funext x
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx w
    · rw [indicator_of_notMem hx, hw₀ x hx]
  have hwExt : Integrable (Ω.indicator w) := by
    rw [hzero]
    exact hw
  have hrec := ae_eq_unitTime_heat_reconstruction_of_unitBall_cutoff
    hweak BU BA hW hA hwExt hAi η hη hηc hηΩ
  change (fun x : Vec n =>
      (∫ y, heatKernel 1 (x - y) • (η y • Ω.indicator w y)) -
        (∫ s in (0 : ℝ)..1, (2 * s) •
          (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) •
            (η y • A₀ i y + (2 * d i y) • Ω.indicator w y))) -
        (∫ s in (0 : ℝ)..1, (2 * s) •
          (∫ y, heatKernel (s ^ 2) (x - y) •
            (-(∑ i : Fin n, d i y • A₀ i y) - lap y • Ω.indicator w y))))
      =ᵐ[(volume : Measure (Vec n))] (fun x => η x • Ω.indicator w x) at hrec
  simp only [hzero, hdecomp] at hrec
  have hsub : Ω' ⊆ Ω := Metric.ball_subset_ball (by norm_num)
  have he' : w =ᵐ[volume.restrict Ω'] u :=
    ae_mono (Measure.restrict_mono hsub le_rfl) he
  have hΩ'meas : MeasurableSet Ω' := Metric.isOpen_ball.measurableSet
  filter_upwards [ae_restrict_of_ae hrec, ae_restrict_mem (μ := volume) hΩ'meas, he']
    with x hx hxΩ hxu
  have hsplit := heatReconstruction_flux_split F R B D hF hR hB hD x (fun i => e i)
  dsimp only at hsplit
  calc
    _ = (∫ y, heatKernel 1 (x - y) • (η y • w y)) -
        (∫ s in (0 : ℝ)..1, (2 * s) •
          (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) •
            (F i y + R i y))) -
        (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)) := by
      change _ = _
      rw [hsplit]
      abel
    _ = η x • w x := hx
    _ = u x := by rw [hηone x hxΩ, one_smul, hxu]

end Schauder
