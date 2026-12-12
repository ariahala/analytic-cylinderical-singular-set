import Schauder.PDE.Heat.Kernel.HeatKernel

open Set Filter MeasureTheory
open scoped NNReal Interval

namespace Schauder

theorem norm_heatKernel_source_convolution_le_sup
    {N M : ℕ} {S : Vec N → Vec M} {L : ℝ}
    (hS : ∀ y, ‖S y‖ ≤ L) {t : ℝ} (ht : 0 < t) (x : Vec N) :
    ‖∫ z : Vec N, heatKernel t z • S (x - z)‖ ≤ L := by
  by_cases hN : N = 0
  · subst N
    have hz (z : Vec 0) : z = 0 := by
      ext i
      exact Fin.elim0 i
    have huniv : (univ : Set (Vec 0)) = {0} := by
      ext z
      simp only [mem_univ, mem_singleton_iff, true_iff]
      exact hz z
    have hc : IsCompact (univ : Set (Vec 0)) := huniv.symm ▸ isCompact_singleton
    letI : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨hc.measure_lt_top⟩
    have hG (z : Vec 0) : heatGaussian z = 1 := by
      rw [hz z]
      simp [heatGaussian]
    have hGi : Integrable (heatGaussian (N := 0)) :=
      (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun z => (hG z).symm)
    have hGp (z : Vec 0) : 0 < heatGaussian z := by rw [hG]; exact zero_lt_one
    have hsupport : Function.support (heatGaussian (N := 0)) = univ :=
      Set.eq_univ_of_forall fun z => (hGp z).ne'
    have hI : 0 < ∫ z : Vec 0, heatGaussian z := by
      rw [integral_pos_iff_support_of_nonneg (fun z => (hGp z).le) hGi, hsupport]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    have hk (z : Vec 0) :
        heatKernel t z = (∫ w : Vec 0, heatGaussian w)⁻¹ * heatGaussian z := by
      simp only [heatKernel, pow_zero, one_mul, hG]
    have hmass : (∫ z : Vec 0, heatKernel t z) = 1 := by
      simp_rw [hk]
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hI.ne'
    have hkernel : Integrable (heatKernel (N := 0) t) := by
      have hkc (z : Vec 0) : heatKernel t z = (∫ w : Vec 0, heatGaussian w)⁻¹ := by
        rw [hk, hG z]
        simp
      exact (integrable_const _).congr (Eventually.of_forall fun z => (hkc z).symm)
    have hkp (z : Vec 0) : 0 < heatKernel t z := by
      rw [hk]
      exact mul_pos (inv_pos.mpr hI) (hGp z)
    have hmajorant : Integrable (fun z : Vec 0 => L * heatKernel t z) :=
      hkernel.const_mul L
    calc
      ‖∫ z : Vec 0, heatKernel t z • S (x - z)‖ ≤
          ∫ z : Vec 0, L * heatKernel t z :=
        norm_integral_le_of_norm_le hmajorant
          (Eventually.of_forall fun z => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hkp z).le]
            calc
              heatKernel t z * ‖S (x - z)‖ ≤ heatKernel t z * L :=
                mul_le_mul_of_nonneg_left (hS (x - z)) (hkp z).le
              _ = L * heatKernel t z := mul_comm _ _)
      _ = L := by
        rw [integral_const_mul, hmass]
        simp
  · letI : NeZero N := ⟨hN⟩
    have hkernel : Integrable (heatKernel (N := N) t) := heatKernel_integrable ht
    have hmajorant : Integrable (fun z : Vec N => L * heatKernel t z) :=
      hkernel.const_mul L
    calc
      ‖∫ z : Vec N, heatKernel t z • S (x - z)‖ ≤
          ∫ z : Vec N, L * heatKernel t z :=
        norm_integral_le_of_norm_le hmajorant
          (Eventually.of_forall fun z => by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (heatKernel_pos (N := N) ht z).le]
            calc
              heatKernel t z * ‖S (x - z)‖ ≤ heatKernel t z * L :=
                mul_le_mul_of_nonneg_left (hS (x - z))
                  (heatKernel_pos (N := N) ht z).le
              _ = L * heatKernel t z := mul_comm _ _)
      _ = L := by
        rw [integral_const_mul, heatKernel_integral_one ht]
        simp

end Schauder
