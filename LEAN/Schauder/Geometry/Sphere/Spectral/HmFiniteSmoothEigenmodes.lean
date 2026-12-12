import Schauder.Geometry.Sphere.Jets.HmCompactAllOrderJetComparison
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity
import Schauder.Geometry.Sphere.Sobolev.HmTangentSectionJet
import Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry

/-! Finite sums of smooth sphere eigenfields and their genuine weighted jets. -/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

open private Schauder.hm_coeFn_sum
  from Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry

variable {I : Type*}

/-- Finite linear combinations in the smooth sphere tangent core. -/
noncomputable def finsetSmoothHmTangentSection (A : LinkAtlas 2 hmSphere) (F : Finset I)
    (c : I → ℝ) (U : I → SmoothHmTangentSection A) : SmoothHmTangentSection A := by
  refine ⟨fun θ => ∑ i ∈ F, c i • (U i).val θ, ?_, ?_⟩
  · intro θ
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [real_inner_smul_left, (U i).property.1 θ, mul_zero]
  · intro j m
    exact ContDiffOn.sum fun i _ => ((U i).property.2 j m).const_smul (c i)

theorem hmWeightedJet_finsetSmoothHmTangentSection (A : LinkAtlas 2 hmSphere)
    (F : Finset I) (c : I → ℝ) (U : I → SmoothHmTangentSection A)
    {s : ℕ} (t : LinkJetIndex A s) (p : Vec 2) :
    hmWeightedJet A (finsetSmoothHmTangentSection A F c U).val t p =
      ∑ i ∈ F, c i • hmWeightedJet A (U i).val t p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let z := finsetSmoothHmTangentSection A ∅ c U
    have hz : (fun θ => (0 : ℝ) • z.val θ + (0 : ℝ) • z.val θ) = z.val := by
      funext θ
      simp only [zero_smul, add_zero, z, finsetSmoothHmTangentSection, Finset.sum_empty]
    have h := hmWeightedJet_linear_combination A z.val z.val z.property.2 z.property.2 0 0 t p
    rw [hz] at h
    simpa only [z, zero_smul, add_zero, Finset.sum_empty] using h
  | insert i F hi ih =>
    let w := finsetSmoothHmTangentSection A F c U
    have he : (finsetSmoothHmTangentSection A (insert i F) c U).val =
        fun θ => c i • (U i).val θ + (1 : ℝ) • w.val θ := by
      funext θ
      simp only [finsetSmoothHmTangentSection, Finset.sum_insert hi, w, one_smul]
    rw [he, hmWeightedJet_linear_combination A _ _ (U i).property.2 w.property.2,
      one_smul, Finset.sum_insert hi]
    exact congrArg (fun z => c i • hmWeightedJet A (U i).val t p + z) ih

theorem hmChartJet_finsetSmoothHmTangentSection (A : LinkAtlas 2 hmSphere)
    (F : Finset I) (c : I → ℝ) (U : I → SmoothHmTangentSection A)
    (i : Fin A.count) (j : ℕ) {p : Vec 2} (hp : p ∈ (A.param i).source) (J : Fin j → Fin 2) :
    hmChartJet (A.param i) (finsetSmoothHmTangentSection A F c U).val j p J =
      ∑ a ∈ F, c a • hmChartJet (A.param i) (U a).val j p J := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let z := finsetSmoothHmTangentSection A ∅ c U
    have hz : (fun θ => (0 : ℝ) • z.val θ + (0 : ℝ) • z.val θ) = z.val := by
      funext θ
      simp only [zero_smul, add_zero, z, finsetSmoothHmTangentSection, Finset.sum_empty]
    have h := hmChartJet_linear_combination A z.val z.val z.property.2 z.property.2 0 0 i j hp J
    rw [hz] at h
    simpa only [z, zero_smul, add_zero, Finset.sum_empty] using h
  | insert a F ha ih =>
    let w := finsetSmoothHmTangentSection A F c U
    have he : (finsetSmoothHmTangentSection A (insert a F) c U).val =
        fun θ => c a • (U a).val θ + (1 : ℝ) • w.val θ := by
      funext θ
      simp only [finsetSmoothHmTangentSection, Finset.sum_insert ha, w, one_smul]
    rw [he, hmChartJet_linear_combination A _ _ (U a).property.2 w.property.2 (c a) 1 i j hp J,
      one_smul, Finset.sum_insert ha]
    exact congrArg (fun z => c a • hmChartJet (A.param i) (U a).val j p J + z) ih

theorem smoothHmTangentSectionJet_finset_val (A : LinkAtlas 2 hmSphere) (s : ℕ)
    (F : Finset I) (c : I → ℝ) (U : I → SmoothHmTangentSection A) :
    (smoothHmTangentSectionJet A s (finsetSmoothHmTangentSection A F c U)).val =
      ∑ i ∈ F, c i • (smoothHmTangentSectionJet A s (U i)).val := by
  apply PiLp.ext
  intro t
  let z := finsetSmoothHmTangentSection A F c U
  let j (i : I) := (smoothHmTangentSectionJet A s (U i)).val t
  let e : LinkJetL2 A s →ₗ[ℝ] Lp (Vec 3) 2 (volume : Measure (Vec 2)) :=
    { toFun := fun v => v t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change (smoothHmTangentSectionJet A s z).val t =
    e (∑ i ∈ F, c i • (smoothHmTangentSectionJet A s (U i)).val)
  rw [map_sum]
  change (smoothHmTangentSectionJet A s z).val t = ∑ i ∈ F, c i • j i
  apply Lp.ext
  have h₀ := ae_smoothHmTangentSobolev A z.val z.property.1 z.property.2 t
  have hrep : ∀ᵐ p ∂(volume : Measure (Vec 2)), ∀ i : F,
      (c i • j i : Lp (Vec 3) 2 (volume : Measure (Vec 2))) p =
        c i • hmWeightedJet A (U i).val t p := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (c i) (j i), ae_smoothHmTangentSobolev A (U i).val
      (U i).property.1 (U i).property.2 t] with p h₁ h₂
    change (c i • j i) p = c i • j i p at h₁
    exact h₁.trans (congrArg (c i • ·) h₂)
  filter_upwards [h₀, Schauder.hm_coeFn_sum F (fun i => c i • j i), hrep] with p hz hs hr
  rw [hz, hs, hmWeightedJet_finsetSmoothHmTangentSection]
  exact Finset.sum_congr rfl (fun i hi => (hr ⟨i, hi⟩).symm)

/-- The eigenmode sum with coefficients `(μ + 2)c` is the ordinary
shift-one rough Laplacian image of the sum with coefficients `c`. -/
theorem shiftedAngular_finsetSmoothHmTangentSection (A : LinkAtlas 2 hmSphere)
    (F : Finset I) (c μ : I → ℝ) (U : I → SmoothHmTangentSection A)
    (hU : ∀ a i p, p ∈ (A.param i).source → μ a • (U a).val (A.param i p) =
      -(∑ J : Fin 2 → Fin 2, (linkChartMetric (A.param i) p)⁻¹ (J 0) (J 1) •
        hmChartJet (A.param i) (U a).val 2 p J) - (U a).val (A.param i p))
    (i : Fin A.count) (p : (A.param i).source) :
    (finsetSmoothHmTangentSection A F (fun a => (μ a + 2) * c a) U).val (A.param i p.val) =
      (finsetSmoothHmTangentSection A F c U).val (A.param i p.val) -
        ∑ J : Fin 2 → Fin 2, (linkChartMetric (A.param i) p.val)⁻¹ (J 0) (J 1) •
          hmChartJet (A.param i) (finsetSmoothHmTangentSection A F c U).val 2 p.val J := by
  let g (J : Fin 2 → Fin 2) := (linkChartMetric (A.param i) p.val)⁻¹ (J 0) (J 1)
  let X (a : I) := (U a).val (A.param i p.val)
  let W (a : I) (J : Fin 2 → Fin 2) := hmChartJet (A.param i) (U a).val 2 p.val J
  change (∑ a ∈ F, ((μ a + 2) * c a) • X a) =
    (∑ a ∈ F, c a • X a) - ∑ J, g J •
      hmChartJet (A.param i) (finsetSmoothHmTangentSection A F c U).val 2 p.val J
  simp only [hmChartJet_finsetSmoothHmTangentSection A F c U i 2 p.property, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((μ a + 2) * c a) • X a = c a • X a - ∑ J, g J • (c a • W a J)
  have hW : (∑ J, g J • (c a • W a J)) = c a • ∑ J, g J • W a J := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun J _ => smul_comm (g J) (c a) (W a J))
  have h := hU a i p.val p.property
  change μ a • X a = -(∑ J, g J • W a J) - X a at h
  rw [hW, ← smul_sub, mul_comm, mul_smul, add_smul, h, two_smul]
  congr 1
  abel

end Schauder
