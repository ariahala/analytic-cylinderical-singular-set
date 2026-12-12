import Schauder.Basic

namespace Schauder

open MeasureTheory Set

/-- The inverse-square integral on a radial annulus is logarithmic in dimension two
and uniformly bounded in higher dimensions. -/
theorem integral_radial_annulus_inv_sq (k : ℕ) (hk : 2 ≤ k)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    let F : Vec k → ℝ := fun x => (Ioo a b).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖
    let V := (volume : Measure (Vec k)).real (Metric.ball 0 1)
    Integrable F ∧
      (k = 2 → (∫ x, F x) = (k : ℝ) * V * Real.log (b / a)) ∧
      (2 < k → (∫ x, F x) ≤ (k : ℝ) * V) := by
  letI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Vec k) := inferInstance
  have hdim : Module.finrank ℝ (Vec k) = k := by simp [Vec]
  let f : ℝ → ℝ := (Ioo a b).indicator (fun r : ℝ => (r ^ 2)⁻¹)
  let g : ℝ → ℝ := fun r => r ^ (k - 1) * (r ^ 2)⁻¹
  let V := (volume : Measure (Vec k)).real (Metric.ball 0 1)
  change Integrable (fun x : Vec k => f ‖x‖) ∧
    (k = 2 → (∫ x : Vec k, f ‖x‖) = (k : ℝ) * V * Real.log (b / a)) ∧
    (2 < k → (∫ x : Vec k, f ‖x‖) ≤ (k : ℝ) * V)
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans hr.1
  have hcompact : Ioo a b ⊆ Icc a b := fun _ hr => ⟨hr.1.le, hr.2.le⟩
  have hg_cont : ContinuousOn g (Icc a b) := by
    change ContinuousOn (fun r : ℝ => r ^ (k - 1) * (r ^ 2)⁻¹) (Icc a b)
    exact (continuous_id.pow (k - 1)).continuousOn.mul
      ((continuous_id.pow 2).continuousOn.inv₀ fun r hr =>
        pow_ne_zero 2 (ne_of_gt (ha.trans_le hr.1)))
  have hg : IntegrableOn g (Ioo a b) :=
    (hg_cont.integrableOn_compact isCompact_Icc).mono_set hcompact
  have hweighted :
      (fun r : ℝ => r ^ (k - 1) • f r) = (Ioo a b).indicator g := by
    funext r
    by_cases hr : r ∈ Ioo a b <;> simp [f, g, hr, smul_eq_mul]
  have hF : Integrable (fun x : Vec k => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (Vec k))), hdim, hweighted]
    have hi : Integrable ((Ioo a b).indicator g) :=
      (integrable_indicator_iff measurableSet_Ioo).2 hg
    exact hi.integrableOn
  have hannulus :
      (∫ r in Ioi (0 : ℝ), (Ioo a b).indicator g r) = ∫ r in Ioo a b, g r := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub]
  have hpolar :
      (∫ x : Vec k, f ‖x‖) = (k : ℝ) * V * (∫ r in Ioo a b, g r) := by
    have h := integral_fun_norm_addHaar (μ := (volume : Measure (Vec k))) f
    rw [hdim, hweighted, hannulus] at h
    simpa only [V, nsmul_eq_mul, smul_eq_mul, mul_assoc] using h
  refine ⟨hF, ?_, ?_⟩
  · intro hk₂
    have hg₂ : EqOn g (fun r : ℝ => r⁻¹) (Ioo a b) := by
      intro r hr
      have hr₀ : r ≠ 0 := ne_of_gt (hsub hr)
      simp only [g, hk₂, Nat.reduceSub, pow_one]
      field_simp [hr₀] <;> ring
    have hlog : (∫ r in Ioo a b, r⁻¹) = Real.log (b / a) := by
      calc
        (∫ r in Ioo a b, r⁻¹) = ∫ r in Ioc a b, r⁻¹ := by
          first
          | exact integral_Ioo_eq_integral_Ioc
          | exact integral_Ioc_eq_integral_Ioo.symm
          | rw [integral_Ioo_eq_integral_Ioc]
          | rw [integral_Ioc_eq_integral_Ioo]
        _ = ∫ r in a..b, r⁻¹ := (intervalIntegral.integral_of_le hab.le).symm
        _ = Real.log (b / a) := integral_inv_of_pos ha (ha.trans hab)
    rw [hpolar, setIntegral_congr_fun measurableSet_Ioo hg₂, hlog]
  · intro hk₃
    have hpow : k - 1 = (k - 3) + 2 := by omega
    have hle : ∀ r ∈ Ioo a b, g r ≤ 1 := by
      intro r hr
      have hr₀ : 0 < r := hsub hr
      have hr₁ : r ≤ 1 := hr.2.le.trans hb
      change r ^ (k - 1) * (r ^ 2)⁻¹ ≤ 1
      rw [hpow, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr₀.ne'), mul_one]
      exact pow_le_one₀ hr₀.le hr₁
    have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo a b) :=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set hcompact
    have hbound : (∫ r in Ioo a b, g r) ≤ 1 := by
      calc
        (∫ r in Ioo a b, g r) ≤ ∫ _ in Ioo a b, (1 : ℝ) :=
          integral_mono_ae hg hone ((ae_restrict_mem measurableSet_Ioo).mono hle)
        _ = b - a := by
          rw [integral_const]
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
        _ ≤ 1 := by linarith only [ha, hb]
    have hcoef : 0 ≤ (k : ℝ) * V :=
      mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
    rw [hpolar]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound hcoef

end Schauder
