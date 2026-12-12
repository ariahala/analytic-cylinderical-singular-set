import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialHolder
import Schauder.Estimates.Translation.DimensionOne.ReflectedRadialWeak
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneSmoothed
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightOneData

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal

private theorem one_radial_norm_inv_smul_le {d : ℕ} {v : Vec d} {t A β : ℝ}
    (ht : 0 < t) (hv : ‖v‖ ≤ A * t ^ β) :
    ‖t⁻¹ • v‖ ≤ A * t ^ (β - 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le),
    Real.rpow_sub ht, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht.le)).trans_eq (by ring)

private theorem degreeOneSmoothedSlice_eq_zero_of_not_mem {n d : ℕ}
    (F : Ioo (0 : ℝ) 1 → Vec n → Vec d) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (y : Vec n) :
    degreeOneSmoothedSlice F t y = 0 := by
  simp [degreeOneSmoothedSlice, degreeOneForcingSlice, ht, traceMollify]

private noncomputable def radialFluxDensity (c : ℝ) (x : ℝ) : ℝ :=
  (if x < 0 then c else 1) * x⁻¹

private theorem reflectedRadialPrimitive_bound {c : ℝ} (hc : |c| ≤ 1) {α K : ℝ≥0}
    (G : ℝ → Vec n → Vec d)
    (h : HolderOnWith K α (degreeOneRadialPrimitive G) (doubledUnit n : Set (Point n)))
    (hs : ∀ p ∈ (doubledUnit n : Set (Point n)), ‖degreeOneRadialPrimitive G p‖ ≤ (K : ℝ)) :
    HolderOnWith (2 * K) α (reflectedRadialPrimitive c G) (doubledUnit n : Set (Point n)) ∧
    ∀ p ∈ (doubledUnit n : Set (Point n)), ‖reflectedRadialPrimitive c G p‖ ≤ (K : ℝ) := by
  let B := degreeOneRadialPrimitive G
  let a (p : Point n) := if p.1 < 0 then c else 1
  have hnorm (p : Point n) : ‖a p‖ ≤ 1 := by
    unfold a
    split
    · simpa only [Real.norm_eq_abs] using hc
    · simp
  have hB (p : Point n) (hp : p ∈ (doubledUnit n : Set (Point n))) :
      ‖B p‖ ≤ (K : ℝ) * |p.1| ^ (α : ℝ) := by
    have hzero : B (0, p.2) = 0 := by simp [B, degreeOneRadialPrimitive]
    have hz : (0, p.2) ∈ (doubledUnit n : Set (Point n)) := by
      refine ⟨?_, hp.2⟩
      change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1
      norm_num
    have hdist : dist p (0, p.2) = |p.1| := by
      simp [Prod.dist_eq, abs_nonneg]
    have hb : dist (B p) (B (0, p.2)) ≤ (K : ℝ) * |p.1| ^ (α : ℝ) := by
      simpa only [hdist] using h.dist_le hp hz
    simpa only [dist_eq_norm, hzero, sub_zero] using hb
  constructor
  · intro p hp q hq
    simp only [edist_nndist]
    rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nndist]
    change dist (a p • B p) (a q • B q) ≤ 2 * (K : ℝ) * dist p q ^ (α : ℝ)
    have hsmall (x : Point n) : ‖a x • B x‖ ≤ ‖B x‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm x)
    by_cases hsame : a p = a q
    · rw [dist_eq_norm, ← hsame, ← smul_sub, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hnorm p)).trans ?_
      change dist (B p) (B q) ≤ _
      exact (h.dist_le hp hq).trans
        (mul_le_mul_of_nonneg_right (by linarith only [K.coe_nonneg]) (Real.rpow_nonneg dist_nonneg _))
    · have hsign :
          p.1 < 0 ∧ 0 ≤ q.1 ∨ q.1 < 0 ∧ 0 ≤ p.1 := by
        by_cases hp' : p.1 < 0 <;> by_cases hq' : q.1 < 0
        · exact (hsame (by simp [a, hp', hq'])).elim
        · exact Or.inl ⟨hp', not_lt.mp hq'⟩
        · exact Or.inr ⟨hq', not_lt.mp hp'⟩
        · exact (hsame (by simp [a, hp', hq'])).elim
      have hcoord : |p.1| ≤ dist p q ∧ |q.1| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq]
        have hb : |p.1| ≤ |p.1 - q.1| ∧ |q.1| ≤ |p.1 - q.1| := by
          rcases hsign with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
          · rw [abs_of_neg hp', abs_of_nonneg hq', abs_of_nonpos (by linarith)]
            constructor <;> linarith
          · rw [abs_of_neg hq', abs_of_nonneg hp', abs_of_nonneg (by linarith)]
            constructor <;> linarith
        exact ⟨hb.1.trans (le_max_left _ _), hb.2.trans (le_max_left _ _)⟩
      rw [dist_eq_norm]
      calc
        _ ≤ ‖B p‖ + ‖B q‖ := (norm_sub_le _ _).trans (add_le_add (hsmall p) (hsmall q))
        _ ≤ (K : ℝ) * dist p q ^ (α : ℝ) + (K : ℝ) * dist p q ^ (α : ℝ) :=
          add_le_add ((hB p hp).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hcoord.1 α.coe_nonneg) K.coe_nonneg))
            ((hB q hq).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hcoord.2 α.coe_nonneg) K.coe_nonneg))
        _ = _ := by ring
  · intro p hp
    change ‖a p • B p‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hnorm p)).trans (hs p hp)

private theorem one_radial_columns {n d : ℕ} {K α L : ℝ≥0} (c : ℝ) (hc : |c| ≤ 1) (hα : 0 < α) (hα₁ : α < 1)
    (F : Ioo (0 : ℝ) 1 → Vec n → Vec d)
    (hsize : ∀ t : Ioo (0 : ℝ) 1, ∀ y, ‖degreeOneSmoothedSlice F t.1 y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ))
    (hcont : ContinuousOn (fun p : Point n => degreeOneSmoothedSlice F p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))))
    (hinc : ∀ (t : Ioo (0 : ℝ) 1), ∀ y ∈ Metric.ball (0 : Vec n) 1,
      ∀ w ∈ Metric.ball (0 : Vec n) 1,
      ‖degreeOneSmoothedSlice F t.1 y - degreeOneSmoothedSlice F t.1 w‖ ≤
        (L : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1) * ‖y - w‖)
    (C : ℝ≥0) (hC : (C : ℝ) = 3 / (α : ℝ) + (L : ℝ) / (1 - (α : ℝ))) :
    ∃ B : Point n → Vec d, HolderOnWith ((2 * C) * K) α B (doubledUnit n : Set (Point n)) ∧
      (∀ p ∈ (doubledUnit n : Set (Point n)), ‖B p‖ ≤ (((2 * C) * K : ℝ≥0) : ℝ)) ∧
      ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
        (∫ p in (doubledUnit n : Set (Point n)), φ p • (radialFluxDensity c p.1 • degreeOneSmoothedSlice F |p.1| p.2)) =
          -(∫ p in (doubledUnit n : Set (Point n)), fderiv ℝ φ p (radialDir n) • B p) := by
  classical
  let M (p : Point n) := degreeOneSmoothedSlice F p.1 p.2
  let G (t : ℝ) (y : Vec n) := t⁻¹ • M (t, y)
  let D (p : Point n) := radialFluxDensity c p.1 • M (|p.1|, p.2)
  let U : Set (Point n) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hm : Measurable M := by
    have h : Measurable (U.piecewise M (fun _ => (0 : Vec d))) :=
      ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn
        (measurableSet_Ioo.prod MeasurableSet.univ)
    convert h using 1
    funext p
    by_cases hp : p ∈ U
    · simp only [piecewise_eq_of_mem U M _ hp]
    · rw [piecewise_eq_of_notMem U M _ hp]
      exact degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun ht => hp ⟨ht, mem_univ _⟩) _
  have hmG (y : Vec n) : AEStronglyMeasurable (fun t => G t y) volume := by
    exact (measurable_id.inv.smul (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hcG (y : Vec n) : ContinuousOn (fun t => G t y) (Ioo (0 : ℝ) 1) := by
    have hi : ContinuousOn (fun t : ℝ => t) (Ioo (0 : ℝ) 1) := continuousOn_id
    exact (hi.inv₀ fun t ht => ht.1.ne').smul
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩))
  have hgsize (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : Vec n) :
      ‖G t y‖ ≤ (K : ℝ) * t ^ ((α : ℝ) - 1) := by
    by_cases ht1 : t < 1
    · exact one_radial_norm_inv_smul_le ht.1 (hsize ⟨t, ht.1, ht1⟩ y)
    · have hz := degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun h => ht1 h.2) y
      simp only [G, M, hz, smul_zero, norm_zero]
      exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg ht.1.le _)
  have hginc (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1)
      (w : Vec n) (hw : w ∈ Metric.ball (0 : Vec n) 1) :
      ‖G t y - G t w‖ ≤ ((L : ℝ) * (K : ℝ) * ‖y - w‖) * t ^ ((α : ℝ) - 2) := by
    by_cases ht1 : t < 1
    · simp only [G, ← smul_sub]
      have h := hinc ⟨t, ht.1, ht1⟩ y hy w hw
      refine (one_radial_norm_inv_smul_le ht.1 (A := (L : ℝ) * (K : ℝ) * ‖y - w‖)
        (β := (α : ℝ) - 1) ?_).trans_eq ?_
      · change ‖degreeOneSmoothedSlice F t y - degreeOneSmoothedSlice F t w‖ ≤ _
        exact h.trans_eq (by ring)
      · rw [show (α : ℝ) - 1 - 1 = (α : ℝ) - 2 by ring]
    · simp only [G, M, degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun h => ht1 h.2),
        smul_zero, sub_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
  have hGi (y : Vec n) : IntervalIntegrable (fun t => G t y) volume 0 1 :=
    one_radial_intervalIntegrable_density (show 0 < (α : ℝ) from hα) (hmG y)
      (fun t ht => hgsize t ht y)
  have hcoef : 3 * (K : ℝ) / (α : ℝ) + ((L : ℝ) * (K : ℝ)) / (1 - (α : ℝ)) ≤
      ((C * K : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, hC]
    apply le_of_eq
    ring
  obtain ⟨hBH, hBsize⟩ := one_radial_primitive_bounds hα hα₁ K.coe_nonneg
    (mul_nonneg L.coe_nonneg K.coe_nonneg) hcoef hGi hgsize hginc
  obtain ⟨hBH', hBS'⟩ := reflectedRadialPrimitive_bound hc G hBH hBsize
  have hBH'' : HolderOnWith ((2 * C) * K) α (reflectedRadialPrimitive c G)
      (doubledUnit n : Set (Point n)) := by
    rw [mul_assoc]
    exact hBH'
  have hBK : (C * K : ℝ≥0) ≤ (2 * C) * K := by
    rw [mul_assoc]
    apply le_mul_of_one_le_left zero_le
    norm_num
  have hBS'' (p : Point n) (hp : p ∈ (doubledUnit n : Set (Point n))) :
      ‖reflectedRadialPrimitive c G p‖ ≤ (((2 * C) * K : ℝ≥0) : ℝ) :=
    (hBS' p hp).trans (NNReal.coe_le_coe.mpr hBK)
  refine ⟨reflectedRadialPrimitive c G, hBH'', hBS'', ?_⟩
  intro φ hφ hφk hφsupp
  have hD₀ : IntegrableOn (fun p : Point n => p.1⁻¹ • M (|p.1|, p.2))
      (doubledUnit n : Set (Point n)) :=
    (degree_one_height_one_integrable_data hα hα₁ 0 K (fun _ => 0) M
      continuous_const.continuousOn (hcont.mono (fun p hp => ⟨hp.1, mem_univ _⟩))
      (by simp) (fun p hp => hsize ⟨p.1, hp.1⟩ p.2)).2.1
  have hDi : IntegrableOn D (doubledUnit n : Set (Point n)) := by
    let a (p : Point n) := if p.1 < 0 then c else 1
    have hm : Measurable a := measurable_const.piecewise
      (measurableSet_Iio.preimage measurable_fst) measurable_const
    have hb (p : Point n) : ‖a p‖ ≤ 1 := by
      unfold a
      split
      · simpa only [Real.norm_eq_abs] using hc
      · simp
    refine (hD₀.bdd_smul 1 hm.aestronglyMeasurable (Eventually.of_forall hb)).congr ?_
    exact Eventually.of_forall fun p => smul_smul (a p) (p.1⁻¹) (M (|p.1|, p.2))
  have hφD : IntegrableOn (fun p => φ p • D p) (doubledUnit n : Set (Point n)) := by
    obtain ⟨A, hA⟩ := hφ.continuous.bounded_above_of_compact_support hφk
    exact hDi.bdd_smul A hφ.continuous.aestronglyMeasurable (Eventually.of_forall hA)
  have hφ' : Continuous (fun p => fderiv ℝ φ p (radialDir n)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'k : HasCompactSupport (fun p => fderiv ℝ φ p (radialDir n)) :=
    hφk.fderiv_apply ℝ (radialDir n)
  have hφBi : IntegrableOn (fun p => fderiv ℝ φ p (radialDir n) • reflectedRadialPrimitive c G p)
      (doubledUnit n : Set (Point n)) := by
    have hφ'i := (hφ'.integrable_of_hasCompactSupport (μ := volume) hφ'k).integrableOn
      (s := (doubledUnit n : Set (Point n)))
    exact hφ'i.smul_bdd (((2 * C) * K : ℝ≥0) : ℝ)
      ((hBH''.continuousOn hα).aestronglyMeasurable (doubledUnit n).isOpen.measurableSet)
      ((ae_restrict_mem (doubledUnit n).isOpen.measurableSet).mono hBS'')
  exact one_radial_reflected_weak_identity c hφ hφsupp hGi hmG hcG
    (fun x hx y => by simp only [G, M, radialFluxDensity, ite_eq_right (not_lt.mpr hx.le),
      one_mul, abs_of_pos hx])
    (fun x hx y => by simp only [G, M, radialFluxDensity, ite_eq_left hx, abs_of_neg hx,
      inv_neg, smul_smul, neg_mul_neg]) hφD hφBi

private theorem exists_reflected_flux_one_radial (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (F : Ioo (0 : ℝ) 1 → Vec n → Vec d),
      (∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ)) →
      (∀ t s y w, ‖F t y - F s w‖ ≤ (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) →
      ∃ B : Point n → Vec d, HolderOnWith (C * K) α B (doubledUnit n : Set (Point n)) ∧
        (∀ p ∈ (doubledUnit n : Set (Point n)), ‖B p‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
          (∫ p in (doubledUnit n : Set (Point n)),
              φ p • (radialFluxDensity c p.1 • degreeOneSmoothedSlice F |p.1| p.2)) =
            -(∫ p in (doubledUnit n : Set (Point n)), fderiv ℝ φ p (radialDir n) • B p) := by
  obtain ⟨L, hL⟩ := exists_degree_one_smoothed_slice_lipschitz n α hα
  have ha₁ : (α : ℝ) < 1 := hα₁
  let C : ℝ≥0 := ⟨3 / (α : ℝ) + (L : ℝ) / (1 - (α : ℝ)),
    add_nonneg (by positivity) (div_nonneg L.coe_nonneg (sub_nonneg.mpr ha₁.le))⟩
  refine ⟨2 * C, fun d K F hsize hinc => ?_⟩
  exact one_radial_columns c hc hα hα₁ F (norm_degreeOneSmoothedSlice_le hsize)
    (continuousOn_degreeOneSmoothedSlice hα hα₁ hinc) (hL d K F hsize hinc) C rfl


/-- The odd radial column of the even-lift divergence field in codimension one. -/
theorem exists_translation_flux_one_radial (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (F : Ioo (0 : ℝ) 1 → Vec n → Vec d),
      (∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ)) →
      (∀ t s y w, ‖F t y - F s w‖ ≤ (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) →
      ∃ B : Point n → Vec d, HolderOnWith (C * K) α B (doubledUnit n : Set (Point n)) ∧
        (∀ p ∈ (doubledUnit n : Set (Point n)), ‖B p‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
          (∫ p in (doubledUnit n : Set (Point n)),
              φ p • (|p.1|⁻¹ • degreeOneSmoothedSlice F |p.1| p.2)) =
            -(∫ p in (doubledUnit n : Set (Point n)), fderiv ℝ φ p (radialDir n) • B p) := by
  have h (x : ℝ) : radialFluxDensity (-1) x = |x|⁻¹ := by
    by_cases hx : x < 0
    · simp only [radialFluxDensity, ite_eq_left hx, neg_one_mul, abs_of_neg hx, inv_neg]
    · simp only [radialFluxDensity, ite_eq_right hx, one_mul, abs_of_nonneg (not_lt.mp hx)]
  simpa only [h] using exists_reflected_flux_one_radial (-1) (by norm_num) n α hα hα₁

end Schauder
