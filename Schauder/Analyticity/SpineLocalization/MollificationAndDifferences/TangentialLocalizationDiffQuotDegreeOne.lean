import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakDegreeOne

/-!
# Tangential difference quotients of the weak degree-one equation
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrableOn_degreeOneOp_test (k : ℕ) {R B : ℝ} {u : Point n → ℝ}
    (hu : ContinuousOn u (cylinder n R)) (hB : ∀ p ∈ cylinder n R, ‖u p‖ ≤ B)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    IntegrableOn (fun p => u p * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1))
      (cylinder n R) := by
  have hφ : ContDiff ℝ 2 (fun p => φ p) := φ.contDiff.of_le (by simp)
  simpa only [degreeOneOp, smul_eq_mul] using
    integrableOn_weightedModelTest k ((k : ℝ) + 1) hu hB hφ

private theorem integrableOn_degreeOneSource_test (k : ℕ) (hk : 1 ≤ k)
    {R B : ℝ} {u : Point n → ℝ} (hu : ContinuousOn u (cylinder n R))
    (hB : ∀ p ∈ cylinder n R, ‖u p‖ ≤ B) (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    IntegrableOn (fun p => u p * φ p * p.1 ^ ((k : ℤ) - 1)) (cylinder n R) := by
  have hExp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hWeight : Continuous (fun p : Point n => φ p * p.1 ^ (k - 1)) :=
    φ.continuous.mul (continuous_fst.pow (k - 1))
  simpa only [hExp, zpow_natCast, mul_assoc] using
    integrableOn_mul_of_cylinder_bound hu hB hWeight

/-- Tangential difference quotients preserve the degree-one weak equation
on any cylinder whose original and shifted copies are in the source cylinder. -/
theorem degree_one_weak_on_tangentialDiffQuot (k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    (_ht : t ≠ 0) (v : Vec n) {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S)
    {z f : Point n → E} (h : degree_one_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    degree_one_weak_on k R (tangentialDiffQuot t v z) (tangentialDiffQuot t v f) := by
  let T := spineRescale (t • v) 1
  have hfitT : ‖t • v‖ + 1 * R ≤ S := by simpa only [one_mul] using hfit
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hfitId : ‖(0 : Vec n)‖ + 1 * R ≤ S := by
    simpa only [norm_zero, one_mul, zero_add] using hRS
  have hId : spineRescale (0 : Vec n) 1 = id := by
    funext p
    apply Prod.ext
    · exact one_mul p.1
    · change 0 + (1 : ℝ) • p.2 = p.2
      rw [one_smul, zero_add]
  have hShift : degree_one_weak_on k R (z ∘ T) (f ∘ T) :=
    degree_one_weak_on_spineRescale k (t • v) zero_lt_one hfitT h
  have hBase : degree_one_weak_on k R z f := by
    simpa only [hId, Function.comp_id] using
      degree_one_weak_on_spineRescale k (0 : Vec n) zero_lt_one hfitId h
  have hT : Continuous T := by
    change Continuous (fun p : Point n => (1 * p.1, t • v + (1 : ℝ) • p.2))
    fun_prop
  have hMapT : MapsTo T (cylinder n R) (cylinder n S) :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one hfitT
  have hMapId : MapsTo id (cylinder n R) (cylinder n S) := by
    rw [← hId]
    exact mapsTo_spineRescale_cylinder (0 : Vec n) zero_lt_one hfitId
  intro φ hEven L
  have hData {u : Point n → E} {A : Point n → Point n} (hA : Continuous A)
      (hMap : MapsTo A (cylinder n R) (cylinder n S)) (hu : ContinuousOn u (cylinder n S))
      (huB : cylSup S u < ⊤) :
      ContinuousOn (fun p => L (u (A p))) (cylinder n R) ∧
        ∀ p ∈ cylinder n R, ‖L (u (A p))‖ ≤ ‖L‖ * (cylSup S u).toReal := by
    refine ⟨L.continuous.comp_continuousOn (hu.comp hA.continuousOn hMap), ?_⟩
    intro p hp
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup huB (hMap hp)) (norm_nonneg _))
  obtain ⟨hzT, hzTB⟩ := hData hT hMapT hz hzB
  obtain ⟨hfT, hfTB⟩ := hData hT hMapT hf hfB
  obtain ⟨hzId, hzIdB⟩ := hData continuous_id hMapId hz hzB
  obtain ⟨hfId, hfIdB⟩ := hData continuous_id hMapId hf hfB
  have hMeas : MeasurableSet (cylinder n R) := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hDiffIntegral (u : Point n → E) (g w : Point n → ℝ)
      (hShiftInt : IntegrableOn (fun p => L (u (T p)) * g p * w p) (cylinder n R))
      (hBaseInt : IntegrableOn (fun p => L (u p) * g p * w p) (cylinder n R)) :
      (∫ p in cylinder n R, L (tangentialDiffQuot t v u p) * g p * w p) =
        t⁻¹ * ((∫ p in cylinder n R, L (u (T p)) * g p * w p) -
          (∫ p in cylinder n R, L (u p) * g p * w p)) := by
    calc
      _ = ∫ p in cylinder n R,
          t⁻¹ * (L (u (T p)) * g p * w p - L (u p) * g p * w p) := by
        apply setIntegral_congr_fun hMeas
        intro p _
        change L (t⁻¹ • (u (T p) - u p)) * g p * w p =
          t⁻¹ * (L (u (T p)) * g p * w p - L (u p) * g p * w p)
        rw [map_smul, map_sub, smul_eq_mul]
        ring
      _ = _ := by rw [integral_const_mul, integral_sub hShiftInt hBaseInt]
  have hShiftEq :
      (∫ p in cylinder n R, L (z (T p)) * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1)) =
        ∫ p in cylinder n R, L (f (T p)) * φ p * p.1 ^ ((k : ℤ) - 1) :=
    hShift φ hEven L
  have hBaseEq := hBase φ hEven L
  have hZDiff := hDiffIntegral z (degreeOneOp k (fun x => φ x)) (fun p => p.1 ^ (k + 1))
    (integrableOn_degreeOneOp_test k hzT hzTB φ) (integrableOn_degreeOneOp_test k hzId hzIdB φ)
  have hFDiff := hDiffIntegral f (fun p => φ p) (fun p => p.1 ^ ((k : ℤ) - 1))
      (integrableOn_degreeOneSource_test k hk hfT hfTB φ)
      (integrableOn_degreeOneSource_test k hk hfId hfIdB φ)
  rw [hZDiff, hFDiff, hShiftEq, hBaseEq]

end Schauder.Analyticity
