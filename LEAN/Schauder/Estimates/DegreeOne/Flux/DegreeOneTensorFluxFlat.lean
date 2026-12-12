import Schauder.Estimates.DegreeOne.Flux.DegreeOneTensorFluxHolder
import Schauder.Estimates.DegreeOne.Flux.DegreeOneTensorFluxWeak
import Schauder.PDE.Radial.Flux.RadialFluxChartTransport
import Schauder.PDE.Radial.Coordinates.FlatCartesianMetric

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_tensor_flux_on_flat_ball :
∀ {k n d : ℕ} (hk : 2 ≤ k) {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (f : Point n → Vec d), cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0) →
    (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    ∀ (i : Fin k),
    let E := Vec k × Vec n
    let L : Vec (k + n) ≃L[ℝ] E := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let b (p : E) : Vec d := if p.1 = 0 then 0 else
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • f (s * ‖p.1‖, p.2)
    let T (j : Fin k) (p : E) : Vec d := (p.1 j / ‖p.1‖) • ((p.1 i / ‖p.1‖) • b p)
    let q (p : E) : Vec d := (p.1 i / ‖p.1‖ ^ 2) • f (‖p.1‖, p.2)
    let C : Fin (k + n) → Vec (k + n) → Vec d :=
      Fin.addCases (fun j x => T j (L x)) (fun _ _ => 0)
    (∀ j, HolderOnWith (6 * K) α (C j) B ∧ ∀ x ∈ B, ‖C j x‖ ≤ (K : ℝ)) ∧
    ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x in B, φ x • q (L x)) =
        -(∫ x in B, ∑ j : Fin (k + n),
          fderiv ℝ φ x (EuclideanSpace.single j 1) • C j x) := by
  intro k n d hk α K hα hα₁ f hf hspine hdecay i E L B b T q C
  let D : Set E := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.addCases (motive := fun j =>
      HolderOnWith (6 * K) α (C j) B ∧ ∀ x ∈ B, ‖C j x‖ ≤ (K : ℝ)) ?_ ?_ j
    · intro a
      simp only [C, Fin.addCases_left]
      have hT : HolderOnWith (6 * K) α (T a) D ∧
          ∀ p ∈ D, ‖T a p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) :=
        degree_one_tensor_flux_holder hk hα hα₁ f hf hspine i a
      refine ⟨holderOnWith_comp_finAddEquivProd hT.1, ?_⟩
      intro x hx
      have hxD : L x ∈ D := mapsTo_finAddEquivProd_ball k n 1 hx
      have hxrad : (L x).1 ∈ Metric.ball (0 : Vec k) 1 := hxD.1
      have hr : ‖(L x).1‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxrad
      have hpow : ‖(L x).1‖ ^ (α : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (norm_nonneg ((L x).1)) hr.le α.coe_nonneg
      calc
        ‖T a (L x)‖ ≤ (K : ℝ) * ‖(L x).1‖ ^ (α : ℝ) := hT.2 (L x) hxD
        _ ≤ (K : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow K.coe_nonneg
    · intro a
      simp only [C, Fin.addCases_right]
      constructor
      · intro x hx y hy
        simp only [edist_self, zero_le]
      · intro x hx
        rw [norm_zero]
        exact K.coe_nonneg
  · exact radialFlux_weak_divergence_flat_of_product q T
      (degree_one_tensor_flux_weak_divergence hk hα hα₁ f hf hspine hdecay i)

end Schauder
