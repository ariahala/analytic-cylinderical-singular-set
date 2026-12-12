import Schauder.PDE.Heat.Kernel.GaussianCancellation
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

open MeasureTheory
open scoped NNReal RealInnerProductSpace

private theorem thirdGaussian_exp {N : ℕ} (w : Vec N) :
    heatGaussian w = Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by
  unfold heatGaussian
  congr 1
  ring

private theorem thirdGaussian_fderiv_eval {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec N → Vec N →L[ℝ] E}
    {w : Vec N} (hf : DifferentiableAt ℝ f w) (u v : Vec N) :
    fderiv ℝ (fun z => f z v) w u = (fderiv ℝ f w u) v := by
  have h := ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp w hf.hasFDerivAt).fderiv
  exact congrArg (fun L : Vec N →L[ℝ] E => L u) h

private theorem thirdGaussian_nested_eval {N : ℕ} (w a b c : Vec N) :
    (fderiv ℝ (fderiv ℝ (fderiv ℝ heatGaussian)) w) a b c =
      fderiv ℝ (fun y : Vec N =>
        fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b) w a := by
  have hG : ContDiff ℝ 3 (heatGaussian : Vec N → ℝ) := by
    rw [show (heatGaussian : Vec N → ℝ) = _ from funext thirdGaussian_exp]
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hD : ContDiff ℝ 2 (fderiv ℝ (heatGaussian : Vec N → ℝ)) :=
    hG.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ))) :=
    hD.fderiv_right (by norm_num)
  let evalB : (Vec N →L[ℝ] (Vec N →L[ℝ] ℝ)) →L[ℝ] (Vec N →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (Vec N →L[ℝ] ℝ) b
  have hDb : ContDiff ℝ 1 (fun z : Vec N => fderiv ℝ (fderiv ℝ heatGaussian) z b) := by
    change ContDiff ℝ 1 (evalB ∘ fderiv ℝ (fderiv ℝ (heatGaussian : Vec N → ℝ)))
    exact evalB.contDiff.comp hD₂
  have hinner (y : Vec N) :
      fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b =
        fderiv ℝ (fderiv ℝ heatGaussian) y b c :=
    thirdGaussian_fderiv_eval (hD.differentiable (by norm_num) y) b c
  rw [funext hinner]
  rw [thirdGaussian_fderiv_eval (hDb.differentiable (by norm_num) w) a c]
  rw [thirdGaussian_fderiv_eval (hD₂.differentiable (by norm_num) w) a b]

private theorem thirdGaussian_nested_formula {N : ℕ} (w a b c : Vec N) :
    let I (u v : Vec N) : ℝ := @inner ℝ (Vec N) _ u v
    let P := I w c * I w b * I w a
    let L := I c b * I w a + I c a * I w b + I b a * I w c
    fderiv ℝ (fun y : Vec N =>
      fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b) w a =
      (L / 4 - P / 8) * heatGaussian w := by
  dsimp only
  simp only [fderiv_fderiv_fderiv_heatGaussian_apply, real_inner_comm]
  ring

private theorem abs_thirdGaussian_inner_mul_le {N : ℕ} (u v y z : Vec N) :
    |(@inner ℝ (Vec N) _ u v) * (@inner ℝ (Vec N) _ y z)| ≤
      (‖u‖ * ‖v‖) * (‖y‖ * ‖z‖) := by
  rw [abs_mul]
  exact mul_le_mul (abs_real_inner_le_norm u v) (abs_real_inner_le_norm y z)
    (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private theorem abs_thirdGaussian_nested_le {N : ℕ} (w a b c : Vec N) :
    |fderiv ℝ (fun y : Vec N =>
        fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b) w a| ≤
      (‖a‖ * ‖b‖ * ‖c‖) * (heatGaussian w * (‖w‖ ^ 3 / 8 + 3 * ‖w‖ / 4)) := by
  let I (u v : Vec N) : ℝ := @inner ℝ (Vec N) _ u v
  let P : ℝ := I w c * I w b * I w a
  let L : ℝ := I c b * I w a + I c a * I w b + I b a * I w c
  let D : ℝ := ‖a‖ * ‖b‖ * ‖c‖
  have hformula :
      fderiv ℝ (fun y : Vec N =>
        fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b) w a =
        (L / 4 - P / 8) * heatGaussian w :=
    thirdGaussian_nested_formula w a b c
  have hG : 0 ≤ heatGaussian w := by
    rw [thirdGaussian_exp]
    exact Real.exp_nonneg _
  have hP : |P| ≤ D * ‖w‖ ^ 3 := by
    dsimp only [P]
    rw [abs_mul]
    calc
      _ ≤ ((‖w‖ * ‖c‖) * (‖w‖ * ‖b‖)) * (‖w‖ * ‖a‖) :=
        mul_le_mul (abs_thirdGaussian_inner_mul_le w c w b) (abs_real_inner_le_norm w a)
          (abs_nonneg _)
          (mul_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg c))
            (mul_nonneg (norm_nonneg w) (norm_nonneg b)))
      _ = _ := by dsimp only [D]; ring
  have hL : |L| ≤ 3 * (D * ‖w‖) := by
    dsimp only [L]
    calc
      _ ≤ |I c b * I w a + I c a * I w b| + |I b a * I w c| :=
        abs_add_le (I c b * I w a + I c a * I w b) (I b a * I w c)
      _ ≤ (|I c b * I w a| + |I c a * I w b|) + |I b a * I w c| :=
        add_le_add (abs_add_le (I c b * I w a) (I c a * I w b))
          (le_refl |I b a * I w c|)
      _ ≤ ((‖c‖ * ‖b‖) * (‖w‖ * ‖a‖) + (‖c‖ * ‖a‖) * (‖w‖ * ‖b‖)) +
          (‖b‖ * ‖a‖) * (‖w‖ * ‖c‖) :=
        add_le_add
          (add_le_add (abs_thirdGaussian_inner_mul_le c b w a)
            (abs_thirdGaussian_inner_mul_le c a w b))
          (abs_thirdGaussian_inner_mul_le b a w c)
      _ = _ := by dsimp only [D]; ring
  have hL₄ : |L / 4| ≤ 3 * (D * ‖w‖) / 4 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact div_le_div_of_nonneg_right hL (by norm_num)
  have hP₈ : |P / 8| ≤ D * ‖w‖ ^ 3 / 8 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    exact div_le_div_of_nonneg_right hP (by norm_num)
  have htriangle : |L / 4 - P / 8| ≤ |L / 4| + |P / 8| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (L / 4) 0 (P / 8)
  have hpoly : |L / 4 - P / 8| ≤ 3 * (D * ‖w‖) / 4 + D * ‖w‖ ^ 3 / 8 :=
    htriangle.trans (add_le_add hL₄ hP₈)
  rw [hformula, abs_mul, abs_of_nonneg hG]
  calc
    _ ≤ (3 * (D * ‖w‖) / 4 + D * ‖w‖ ^ 3 / 8) * heatGaussian w :=
      mul_le_mul_of_nonneg_right hpoly hG
    _ = _ := by
      change _ = D * (heatGaussian w * (‖w‖ ^ 3 / 8 + 3 * ‖w‖ / 4))
      ring

private noncomputable def thirdGaussianProfile {N : ℕ} (s : ℝ) (w : Vec N) : ℝ :=
  heatGaussian w * (‖w‖ ^ 3 / 8 + 3 * ‖w‖ / 4) * ‖w‖ ^ s

private theorem integrable_thirdGaussianProfile {N : ℕ} [Nontrivial (Vec N)]
    {s : ℝ} (hs : 0 ≤ s) : Integrable (thirdGaussianProfile s : Vec N → ℝ) := by
  have moment (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun w : Vec N => heatGaussian w * ‖w‖ ^ t) := by
    simpa only [thirdGaussian_exp, one_mul] using
      integrable_gaussian_temperate_moment (volume : Measure (Vec N))
        (a := (1 / 4 : ℝ)) (by norm_num) ht
        (fun _ => 1) (Function.HasTemperateGrowth.const 1)
  have hsplit : (thirdGaussianProfile s : Vec N → ℝ) = fun w =>
      (1 / 8 : ℝ) * (heatGaussian w * ‖w‖ ^ (s + 3)) +
        (3 / 4 : ℝ) * (heatGaussian w * ‖w‖ ^ (s + 1)) := by
    funext w
    have hpow (k : ℕ) (hk : 0 < k) : ‖w‖ ^ k * ‖w‖ ^ s = ‖w‖ ^ (s + (k : ℝ)) := by
      by_cases hw : ‖w‖ = 0
      · have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        rw [hw, zero_pow (Nat.ne_of_gt hk), zero_mul,
          Real.zero_rpow (ne_of_gt (add_pos_of_nonneg_of_pos hs hk'))]
      · rw [mul_comm, ← Real.rpow_natCast,
          ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))]
    calc
      thirdGaussianProfile s w =
          (1 / 8 : ℝ) * (heatGaussian w * (‖w‖ ^ (3 : ℕ) * ‖w‖ ^ s)) +
            (3 / 4 : ℝ) * (heatGaussian w * (‖w‖ ^ (1 : ℕ) * ‖w‖ ^ s)) := by
        unfold thirdGaussianProfile
        ring
      _ = _ := by
        simp only [hpow 3 (by decide), hpow 1 (by decide), Nat.cast_ofNat, Nat.cast_one]
  rw [hsplit]
  exact ((moment (s + 3) (by positivity)).const_mul _).add
    ((moment (s + 1) (by positivity)).const_mul _)

/-- The unit Gaussian third directional convolution is bounded by an explicit
radial Hölder moment, independently of the target dimension. -/
theorem norm_unitGaussian_third_directional_convolution_le_holder
    {N q : ℕ} {α M : ℝ≥0} {F : Vec N → Vec q}
    (hα : 0 < α) (_hα₁ : α < 1) (hF : HolderOnWith M α F Set.univ)
    (x a b c : Vec N) :
    ‖∫ w : Vec N, (fderiv ℝ (fderiv ℝ (fderiv ℝ heatGaussian)) w) a b c • F (x - w)‖ ≤
      (M : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ *
        ∫ w : Vec N, heatGaussian w * (‖w‖ ^ 3 / 8 + 3 * ‖w‖ / 4) *
          Real.rpow ‖w‖ (α : ℝ) := by
  rcases subsingleton_or_nontrivial (Vec N) with hN | hN
  · let _ : Subsingleton (Vec N) := hN
    simp [show c = 0 from Subsingleton.elim _ _]
  let _ : Nontrivial (Vec N) := hN
  have hF' : HolderWith M α F := by
    intro y z
    exact hF y (Set.mem_univ y) z (Set.mem_univ z)
  let κ (w : Vec N) := fderiv ℝ (fun y : Vec N =>
    fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z c) y b) w a
  let D : ℝ := ‖a‖ * ‖b‖ * ‖c‖
  have hκ : Integrable κ := by
    simpa only [κ, Real.rpow_zero, mul_one] using
      integrable_heatGaussian_third_moment (s := 0) le_rfl c b a
  have hzero : (∫ w, κ w) = 0 :=
    integral_heatGaussian_third_eq_zero c b a
  have habs (w : Vec N) : |‖w‖ ^ (α : ℝ)| = ‖w‖ ^ (α : ℝ) :=
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)
  have hm : Integrable (fun w => |κ w| * ‖w‖ ^ (α : ℝ)) := by
    simpa only [κ, norm_mul, Real.norm_eq_abs, habs] using
      (integrable_heatGaussian_third_moment (s := (α : ℝ)) (by positivity) c b a).norm
  have hp : Integrable (thirdGaussianProfile (α : ℝ) : Vec N → ℝ) :=
    integrable_thirdGaussianProfile (by positivity)
  have hpoint (w : Vec N) :
      |κ w| * ‖w‖ ^ (α : ℝ) ≤ D * thirdGaussianProfile (α : ℝ) w := by
    calc
      _ ≤ (D * (heatGaussian w * (‖w‖ ^ 3 / 8 + 3 * ‖w‖ / 4))) * ‖w‖ ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (abs_thirdGaussian_nested_le w a b c)
          (Real.rpow_nonneg (norm_nonneg w) _)
      _ = _ := by rw [thirdGaussianProfile, mul_assoc]
  have hmoment := integral_mono_ae hm (hp.const_mul D) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hmoment
  have hconv := norm_integral_sub_smul_le_holder_moment hα hF' hκ hzero hm 1 zero_le_one x
  simp only [one_smul, Real.one_rpow, mul_one] at hconv
  simp_rw [thirdGaussian_nested_eval]
  change ‖∫ w, κ w • F (x - w)‖ ≤
    (M : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ * ∫ w, thirdGaussianProfile (α : ℝ) w
  calc
    _ ≤ (M : ℝ) * (D * ∫ w, thirdGaussianProfile (α : ℝ) w) :=
      hconv.trans (mul_le_mul_of_nonneg_left hmoment M.property)
    _ = _ := by dsimp only [D]; ring

end Schauder
