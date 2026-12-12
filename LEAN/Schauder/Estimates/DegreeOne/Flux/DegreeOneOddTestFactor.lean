import Schauder.Basic

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem exists_smooth_even_factor_of_odd_radial_test :
∀ {n : ℕ} (φ : Point n → ℝ),
    ContDiff ℝ ∞ φ → (∀ p : Point n, φ (-p.1, p.2) = -φ p) →
    ∃ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ p : Point n, ψ (-p.1, p.2) = ψ p) ∧
      (∀ p : Point n, φ p = p.1 * ψ p) ∧ tsupport ψ ⊆ tsupport φ := by
  intro n φ hφ hodd
  let D : Point n → ℝ := dirDeriv (radialDir n) φ
  let g (p : Point n) (t : ℝ) : ℝ := D (t * p.1, p.2)
  let ψ (p : Point n) : ℝ := ∫ t in Ioc (0 : ℝ) 1, g p t
  have hD : ContDiff ℝ ∞ D := by
    have hF : ContDiff ℝ ∞ (fderiv ℝ φ) :=
      hφ.fderiv_right (by simp)
    change ContDiff ℝ ∞ (fun p => fderiv ℝ φ p (radialDir n))
    exact hF.clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    change ContDiff ℝ ∞ (fun x : Point n × ℝ => D (x.2 * x.1.1, x.1.2))
    exact hD.comp (by fun_prop)
  have hψ : ContDiff ℝ ∞ ψ := by
    have hcompact : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    have hsubset : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self
    have hfinite : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hfiniteIoc : volume (Ioc (0 : ℝ) 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite (measure_mono hsubset)
    change ContDiff ℝ ∞ (fun p => ∫ t in Ioc (0 : ℝ) 1, g p t)
    apply ContDiff.parametric_integral
    all_goals
      first
      | exact hcompact
      | exact hsubset
      | exact hfiniteIoc
      | exact hg
      | exact measurableSet_Ioc
  have hzero (y : Vec n) : φ (0, y) = 0 := by
    have h := hodd ((0, y) : Point n)
    simp only [neg_zero] at h
    linarith only [h]
  have hfactor (p : Point n) : φ p = p.1 * ψ p := by
    have hline (t : ℝ) :
        HasDerivAt (fun s : ℝ => (s * p.1, p.2)) (p.1, 0) t := by
      have h := ((hasDerivAt_id t).smul_const ((p.1, 0) : Point n)).add_const
        ((0, p.2) : Point n)
      simpa [Prod.smul_mk, smul_eq_mul] using h
    have hv : ((p.1, 0) : Point n) = p.1 • radialDir n := by
      simp [radialDir, Prod.smul_mk, smul_eq_mul]
    have hd (t : ℝ) :
        HasDerivAt (fun s : ℝ => φ (s * p.1, p.2))
          (p.1 * D (t * p.1, p.2)) t := by
      have hφ' := (hφ.differentiable (by simp) (t * p.1, p.2)).hasFDerivAt
      have hcomp := hφ'.comp_hasDerivAt t (hline t)
      simp only [Function.comp_def, hv, map_smul, smul_eq_mul] at hcomp
      change HasDerivAt (fun s : ℝ => φ (s * p.1, p.2))
        (p.1 * fderiv ℝ φ (t * p.1, p.2) (radialDir n)) t
      with_unfolding_all
        exact hcomp
    have hcont : Continuous (fun t : ℝ => p.1 * D (t * p.1, p.2)) :=
      continuous_const.mul (hD.continuous.comp (by fun_prop))
    have hFTC : (∫ t in (0 : ℝ)..1, p.1 * D (t * p.1, p.2)) =
        φ (1 * p.1, p.2) - φ (0 * p.1, p.2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hd t) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_const_mul, one_mul, zero_mul, hzero, sub_zero] at hFTC
    exact hFTC.symm
  refine ⟨ψ, hψ, ?_, hfactor, ?_⟩
  · intro p
    by_cases hr : p.1 = 0
    · change ψ (-p.1, p.2) = ψ (p.1, p.2)
      rw [hr, neg_zero]
    · have h := hfactor ((-p.1, p.2) : Point n)
      change φ (-p.1, p.2) = (-p.1) * ψ (-p.1, p.2) at h
      rw [hodd p, neg_mul] at h
      have heq : φ p = p.1 * ψ (-p.1, p.2) := by
        simpa only [neg_neg] using congrArg Neg.neg h
      exact mul_left_cancel₀ hr (heq.symm.trans (hfactor p))
  · have hclosed : IsClosed (tsupport φ) := isClosed_closure
    apply closure_minimal _ hclosed
    intro p hp
    by_contra hpφ
    have hlocal : φ =ᶠ[𝓝 p] (fun _ : Point n => (0 : ℝ)) := by
      have hmem : (tsupport φ)ᶜ ∈ 𝓝 p := hclosed.isOpen_compl.mem_nhds hpφ
      filter_upwards [hmem] with q hq
      by_contra hne
      exact hq (subset_closure (show q ∈ Function.support φ from hne))
    apply (show ψ p ≠ 0 from hp)
    by_cases hr : p.1 = 0
    · have hderiv : fderiv ℝ φ p = fderiv ℝ (fun _ : Point n => (0 : ℝ)) p :=
        hlocal.fderiv_eq
      have hDp : D p = 0 := by
        simp [D, dirDeriv, hderiv]
      have hline (t : ℝ) : ((t * p.1, p.2) : Point n) = p :=
        Prod.ext (by simp only [hr, mul_zero]) rfl
      change (∫ t in Ioc (0 : ℝ) 1, D (t * p.1, p.2)) = 0
      simp only [hline, hDp, integral_zero]
    · have hpzero : φ p = 0 := hlocal.eq_of_nhds
      exact (mul_eq_zero.mp ((hfactor p).symm.trans hpzero)).resolve_left hr

end Schauder
