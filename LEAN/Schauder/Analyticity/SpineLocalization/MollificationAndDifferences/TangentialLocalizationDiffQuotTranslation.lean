import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTranslation

/-!
# Tangential difference quotients in the translation-mode weak identity
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators ContDiff

variable {n d : ℕ}

/-- Tangential difference quotients preserve the translation-mode weak
identity on the smaller cylinder, including for tests that meet the spine. -/
theorem translation_weak_on_tangentialDiffQuot (k : ℕ) (hk : 2 ≤ k)
    {t R S : ℝ} (_ht : t ≠ 0) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {z f : Point n → Vec d} (h : translation_weak_on k S z f)
    (hz : ContinuousOn z (cylinder n S)) (hf : ContinuousOn f (cylinder n S))
    (hzB : cylSup S z < ⊤) (hfB : cylSup S f < ⊤) :
    translation_weak_on k R (tangentialDiffQuot t v z) (tangentialDiffQuot t v f) := by
  intro φ hEven a
  let T := spineRescale (t • v) 1
  have hfit₁ : ‖t • v‖ + 1 * R ≤ S := by simpa only [one_mul] using hfit
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hfit₀ : ‖(0 : Vec n)‖ + 1 * R ≤ S := by
    simpa only [norm_zero, one_mul, zero_add] using hRS
  have hId : spineRescale (0 : Vec n) 1 = id := by
    funext p
    rcases p with ⟨r, y⟩
    simp only [spineRescale, one_mul, one_smul, zero_add, id_eq]
  have hmap : MapsTo T (cylinder n R) (cylinder n S) :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one hfit₁
  have hmapId : MapsTo (id : Point n → Point n) (cylinder n R) (cylinder n S) := by
    simpa only [hId] using mapsTo_spineRescale_cylinder (0 : Vec n) zero_lt_one hfit₀
  have hT : Continuous T := by
    change Continuous (fun p : Point n => (1 * p.1, t • v + (1 : ℝ) • p.2))
    simp only [one_mul, one_smul]
    exact continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hShift : translation_weak_on k R (z ∘ T) (f ∘ T) := by
    change translation_weak_on k R (fun p => z (spineRescale (t • v) 1 p))
      (f ∘ spineRescale (t • v) 1)
    simpa only [inv_one, one_smul] using
      translation_weak_on_spineRescale k (t • v) zero_lt_one hfit₁ h
  have hRestrict : translation_weak_on k R z f := by
    simpa only [hId, inv_one, one_smul, id_eq, Function.comp_id] using
      translation_weak_on_spineRescale k (0 : Vec n) zero_lt_one hfit₀ h
  let L (u : Point n → Vec d) (p : Point n) :=
    u p a * translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1)
  let F (u : Point n → Vec d) (p : Point n) :=
    u p a * φ p * p.1 ^ ((k : ℤ) - 2)
  have hData (u : Point n → Vec d) (hu : ContinuousOn u (cylinder n S))
      (huB : cylSup S u < ⊤) (A : Point n → Point n) (hA : Continuous A)
      (hmapA : MapsTo A (cylinder n R) (cylinder n S)) :
      ContinuousOn (fun p => u (A p) a) (cylinder n R) ∧
      ∀ p ∈ cylinder n R, ‖u (A p) a‖ ≤ (cylSup S u).toReal := by
    refine ⟨(EuclideanSpace.proj a).continuous.comp_continuousOn
      (hu.comp hA.continuousOn hmapA), ?_⟩
    intro p hp
    exact (PiLp.norm_apply_le (u (A p)) a).trans (norm_le_toReal_cylSup huB (hmapA hp))
  have hPowL : ((k - 2 + 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hPowR : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hφ₂ : ContDiff ℝ 2 (fun p => φ p) := φ.contDiff.of_le (by simp)
  have hIntL {u : Point n → Vec d} {B : ℝ}
      (hu : ContinuousOn (fun p => u p a) (cylinder n R))
      (hB : ∀ p ∈ cylinder n R, ‖u p a‖ ≤ B) :
      IntegrableOn (L u) (cylinder n R) := by
    simpa only [L, ← hPowL, zpow_natCast, translationOp, smul_eq_mul] using
      integrableOn_weightedModelTest (k - 2) ((k : ℝ) - 1) hu hB hφ₂
  have hIntF {u : Point n → Vec d} {B : ℝ}
      (hu : ContinuousOn (fun p => u p a) (cylinder n R))
      (hB : ∀ p ∈ cylinder n R, ‖u p a‖ ≤ B) :
      IntegrableOn (F u) (cylinder n R) := by
    have hWeight : Continuous (fun p : Point n => φ p * p.1 ^ (k - 2)) :=
      φ.contDiff.continuous.mul (continuous_fst.pow _)
    simpa only [F, ← hPowR, zpow_natCast, mul_assoc] using
      integrableOn_mul_of_cylinder_bound hu hB hWeight
  obtain ⟨hzTC, hzTB⟩ := hData z hz hzB T hT hmap
  obtain ⟨hfTC, hfTB⟩ := hData f hf hfB T hT hmap
  obtain ⟨hzRC, hzRB⟩ := hData z hz hzB id continuous_id hmapId
  obtain ⟨hfRC, hfRB⟩ := hData f hf hfB id continuous_id hmapId
  have hLShift : IntegrableOn (L (z ∘ T)) (cylinder n R) := hIntL hzTC hzTB
  have hLRestrict : IntegrableOn (L z) (cylinder n R) := hIntL hzRC hzRB
  have hFShift : IntegrableOn (F (f ∘ T)) (cylinder n R) := hIntF hfTC hfTB
  have hFRestrict : IntegrableOn (F f) (cylinder n R) := hIntF hfRC hfRB
  have hL : L (tangentialDiffQuot t v z) =
      fun p => t⁻¹ * (L (z ∘ T) p - L z p) := by
    funext p
    simp only [L, T, tangentialDiffQuot, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Function.comp_apply]
    ring
  have hF : F (tangentialDiffQuot t v f) =
      fun p => t⁻¹ * (F (f ∘ T) p - F f p) := by
    funext p
    simp only [F, T, tangentialDiffQuot, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Function.comp_apply]
    ring
  have hEqShift : (∫ p in cylinder n R, L (z ∘ T) p) = ∫ p in cylinder n R, F (f ∘ T) p :=
    hShift φ hEven a
  have hEqRestrict : (∫ p in cylinder n R, L z p) = ∫ p in cylinder n R, F f p :=
    hRestrict φ hEven a
  change (∫ p in cylinder n R, L (tangentialDiffQuot t v z) p) =
    ∫ p in cylinder n R, F (tangentialDiffQuot t v f) p
  rw [hL, hF, integral_const_mul, integral_const_mul, integral_sub hLShift hLRestrict,
    integral_sub hFShift hFRestrict, hEqShift, hEqRestrict]

end Schauder.Analyticity
