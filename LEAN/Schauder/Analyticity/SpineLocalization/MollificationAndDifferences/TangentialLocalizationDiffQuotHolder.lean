import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot

/-!
# Tangential Hölder bounds for signed difference quotients
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Hölder bound on the tangential derivative gives the same increment bound
for all nonzero signed difference quotients that fit in the data cylinder. -/
theorem norm_sub_tangentialDiffQuot_le_dirDeriv (α B : ℝ≥0) {t : ℝ} (ht : t ≠ 0)
    (v : Vec n) {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n S))
    (hH : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖dirDeriv (0, v) u p - dirDeriv (0, v) u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ))
    {p q : Point n} (hp : p ∈ cylinder n R) (hq : q ∈ cylinder n R) :
    ‖tangentialDiffQuot t v u p - tangentialDiffQuot t v u q‖ ≤
      (B : ℝ) * jointDist p q ^ (α : ℝ) := by
  let T (b : ℝ) := spineRescale ((b * t) • v) 1
  let g (b : ℝ) := u (T b p) - u (T b q)
  have hmem {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {x : Point n} (hx : x ∈ cylinder n R) :
      T b x ∈ cylinder n S := by
    have hn : ‖(b * t) • v‖ ≤ ‖t • v‖ := by
      rw [mul_smul, norm_smul b, Real.norm_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    exact mapsTo_spineRescale_cylinder ((b * t) • v) zero_lt_one (by linarith only [hn, hfit]) hx
  have hpath (x : Point n) (b : ℝ) : HasDerivAt (fun z => T z x) (t • (0, v)) b := by
    have hs : HasDerivAt (fun z : ℝ => z * t) t b := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id b).mul_const t
    have hy : HasDerivAt (fun z : ℝ => (z * t) • v + x.2) (t • v) b := (hs.smul_const v).add_const x.2
    simpa only [T, spineRescale, one_mul, one_smul, Prod.smul_mk, smul_zero] using
      (hasDerivAt_const b x.1).prodMk hy
  have hd {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {x : Point n} (hx : x ∈ cylinder n R) :
      HasDerivAt (fun z => u (T z x)) (t • dirDeriv (0, v) u (T b x)) b := by
    have hS : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
    have huAt := (hu.contDiffAt (hS.mem_nhds (hmem hb hx))).differentiableAt one_ne_zero
    have hDer := huAt.hasFDerivAt.comp_hasDerivAt b (hpath x b)
    simpa only [map_smul, dirDeriv, Function.comp_def] using hDer
  have hStep : ‖g 1 - g 0‖ ≤ |t| * ((B : ℝ) * jointDist p q ^ (α : ℝ)) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun b =>
      t • (dirDeriv (0, v) u (T b p) - dirDeriv (0, v) u (T b q)))
    · intro b hb
      rw [smul_sub]
      exact ((hd hb hp).sub (hd hb hq)).hasDerivWithinAt
    · intro b hb
      have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le⟩
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hh := hH _ (hmem hb' hp) _ (hmem hb' hq)
      simpa only [T, jointDist_spineRescale _ zero_le_one, one_mul] using hh
  have hEq : tangentialDiffQuot t v u p - tangentialDiffQuot t v u q = t⁻¹ • (g 1 - g 0) := by
    simp only [tangentialDiffQuot, ← smul_sub, g, T, one_mul, zero_mul, zero_smul,
      spineRescale, one_smul, zero_add]
    congr 1
    abel
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left hStep (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul])

end Schauder.Analyticity
