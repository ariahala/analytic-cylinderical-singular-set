import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators

/-!
# Model operators under tangential difference quotients
-/

namespace Schauder.Analyticity

open Filter Set
open scoped BigOperators ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_spineShift (a : Vec n) :
    ContDiff ℝ 2 (spineRescale a 1) := by
  have h : spineRescale a 1 = fun p : Point n => (p.1, a + p.2) := by
    funext p
    simp only [spineRescale, one_mul, one_smul]
  rw [h]
  fun_prop

private theorem dirDeriv_tangentialDiffQuot (t : ℝ) (v : Vec n) (w : Point n)
    {u : Point n → E} {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hs : DifferentiableAt ℝ u (spineRescale (t • v) 1 p)) :
    dirDeriv w (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (dirDeriv w u) p := by
  let T := spineRescale (t • v) 1
  have hT : DifferentiableAt ℝ T p :=
    (contDiff_spineShift (t • v)).contDiffAt.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (u ∘ T) p := hs.comp p hT
  have hShift := dirDeriv_spineRescale_smul (t • v) 1 1 hs w
  simp only [one_smul, one_mul] at hShift
  change dirDeriv w (u ∘ T) p = dirDeriv w u (T p) at hShift
  change fderiv ℝ (t⁻¹ • (u ∘ T - u)) p w = _
  rw [fderiv_const_smul (hc.sub hu), fderiv_sub hc hu, smul_apply, sub_apply]
  change t⁻¹ • (dirDeriv w (u ∘ T) p - dirDeriv w u p) =
    t⁻¹ • (dirDeriv w u (T p) - dirDeriv w u p)
  rw [hShift]

private theorem dirDeriv_dirDeriv_tangentialDiffQuot (t : ℝ) (v : Vec n) (w a : Point n)
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p)
    (hs : ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p)) :
    dirDeriv a (dirDeriv w (tangentialDiffQuot t v u)) p =
      tangentialDiffQuot t v (dirDeriv a (dirDeriv w u)) p := by
  let T := spineRescale (t • v) 1
  have hT : ContinuousAt T p := (contDiff_spineShift (t • v)).continuous.continuousAt
  have hnear : dirDeriv w (tangentialDiffQuot t v u) =ᶠ[nhds p]
      tangentialDiffQuot t v (dirDeriv w u) := by
    filter_upwards [hu.eventually (by norm_num), hT.eventually (hs.eventually (by norm_num))]
      with q hq hTq
    exact dirDeriv_tangentialDiffQuot t v w (hq.differentiableAt (by norm_num))
      (hTq.differentiableAt (by norm_num))
  have hDu : DifferentiableAt ℝ (dirDeriv w u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hDs : DifferentiableAt ℝ (dirDeriv w u) (T p) :=
    ((hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  calc
    _ = dirDeriv a (tangentialDiffQuot t v (dirDeriv w u)) p :=
      congrArg (fun L : Point n →L[ℝ] E => L a) hnear.fderiv_eq
    _ = _ := dirDeriv_tangentialDiffQuot t v a hDu hDs

/-- The translation-mode operator commutes with the axial quotient. -/
theorem translationOp_tangentialDiffQuot (k : ℕ) (t : ℝ) (v : Vec n)
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p)
    (hshift : ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p)) :
    translationOp k (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (translationOp k u) p := by
  have hrad : (spineRescale (t • v) 1 p).1 = p.1 := one_mul _
  unfold translationOp
  simp only [dirDeriv_dirDeriv_tangentialDiffQuot t v _ _ hu hshift,
    dirDeriv_tangentialDiffQuot t v _ (hu.differentiableAt (by norm_num))
      (hshift.differentiableAt (by norm_num))]
  simp only [tangentialDiffQuot, hrad, smul_sub, smul_add, smul_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]
  rw [mul_comm (((k : ℝ) - 1) / p.1) t⁻¹]
  abel

/-- The degree-one operator commutes with the axial quotient. -/
theorem degreeOneOp_tangentialDiffQuot (k : ℕ) (t : ℝ) (v : Vec n)
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p)
    (hshift : ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p)) :
    degreeOneOp k (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (degreeOneOp k u) p := by
  have hrad : (spineRescale (t • v) 1 p).1 = p.1 := one_mul _
  unfold degreeOneOp
  simp only [dirDeriv_dirDeriv_tangentialDiffQuot t v _ _ hu hshift,
    dirDeriv_tangentialDiffQuot t v _ (hu.differentiableAt (by norm_num))
      (hshift.differentiableAt (by norm_num))]
  simp only [tangentialDiffQuot, hrad, smul_sub, smul_add, smul_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]
  rw [mul_comm (((k : ℝ) + 1) / p.1) t⁻¹]
  abel

/-- A translation solution and its weighted forcing can both be differenced
on the smaller cylinder when the shifted cylinder fits. -/
theorem translationOp_tangentialDiffQuot_eq_source (k : ℕ) (t : ℝ) (v : Vec n)
    {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S) {u f : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, translationOp k u p = p.1⁻¹ • f p) :
    ∀ p ∈ cylinder n R, translationOp k (tangentialDiffQuot t v u) p =
      p.1⁻¹ • tangentialDiffQuot t v f p := by
  intro p hp
  let T := spineRescale (t • v) 1
  have hmap := mapsTo_spineRescale_cylinder (t • v) (ρ := 1) (by norm_num)
    (by simpa only [one_mul] using hfit)
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hpS : p ∈ cylinder n S :=
    ⟨⟨hp.1.1, hp.1.2.trans_le ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit)⟩,
      Metric.ball_subset_ball ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) hp.2⟩
  have hpT : T p ∈ cylinder n S := hmap hp
  have hrad : (T p).1 = p.1 := one_mul _
  rw [translationOp_tangentialDiffQuot k t v (hu.contDiffAt (hOpen.mem_nhds hpS))
    (hu.contDiffAt (hOpen.mem_nhds hpT))]
  change t⁻¹ • (translationOp k u (T p) - translationOp k u p) =
    p.1⁻¹ • (t⁻¹ • (f (T p) - f p))
  rw [hEq (T p) hpT, hEq p hpS, hrad, ← smul_sub, smul_comm t⁻¹ p.1⁻¹]

/-- A degree-one solution and its weighted forcing can both be differenced
on the smaller cylinder when the shifted cylinder fits. -/
theorem degreeOneOp_tangentialDiffQuot_eq_source (k : ℕ) (t : ℝ) (v : Vec n)
    {R S : ℝ} (hfit : ‖t • v‖ + R ≤ S) {u f : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, degreeOneOp k u p = (p.1 ^ 2)⁻¹ • f p) :
    ∀ p ∈ cylinder n R, degreeOneOp k (tangentialDiffQuot t v u) p =
      (p.1 ^ 2)⁻¹ • tangentialDiffQuot t v f p := by
  intro p hp
  let T := spineRescale (t • v) 1
  have hmap := mapsTo_spineRescale_cylinder (t • v) (ρ := 1) (by norm_num)
    (by simpa only [one_mul] using hfit)
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hpS : p ∈ cylinder n S :=
    ⟨⟨hp.1.1, hp.1.2.trans_le ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit)⟩,
      Metric.ball_subset_ball ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) hp.2⟩
  have hpT : T p ∈ cylinder n S := hmap hp
  have hrad : (T p).1 = p.1 := one_mul _
  rw [degreeOneOp_tangentialDiffQuot k t v (hu.contDiffAt (hOpen.mem_nhds hpS))
    (hu.contDiffAt (hOpen.mem_nhds hpT))]
  change t⁻¹ • (degreeOneOp k u (T p) - degreeOneOp k u p) =
    (p.1 ^ 2)⁻¹ • (t⁻¹ • (f (T p) - f p))
  rw [hEq (T p) hpT, hEq p hpS, hrad, ← smul_sub, smul_comm t⁻¹ (p.1 ^ 2)⁻¹]

end Schauder.Analyticity
