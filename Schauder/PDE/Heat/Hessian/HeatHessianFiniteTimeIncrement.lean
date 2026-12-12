import Schauder.PDE.Heat.Hessian.HeatHessianTimeSplitAssembly
import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeUpperIntegral
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open MeasureTheory Set
open scoped NNReal ENNReal Interval

/-- Combine a short-time power bound and a finite long-time lower integral
bound for the time integral of the norm. -/
theorem integral_norm_heat_increment_le_of_split_bounds
    {E : Type*} [NormedAddCommGroup E] (h : ℝ → E)
    {T σ α M : ℝ} (hσ : 0 < σ) (hσT : σ ≤ T)
    (hα : 0 < α) (hM : 0 ≤ M) (B : ℝ≥0)
    (hi : IntegrableOn h (Set.Ioc 0 T) volume)
    (hshort : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 σ)),
      ‖h t‖ ≤ M * t ^ (α / 2 - 1))
    (hlong : (∫⁻ t in Set.Ioc σ T, ENNReal.ofReal ‖h t‖ ∂volume) ≤
      (B : ℝ≥0∞)) :
    (∫ t in Set.Ioc 0 T, ‖h t‖ ∂volume) ≤
      M * (σ ^ (α / 2) / (α / 2)) + (B : ℝ) := by
  have hiNorm : Integrable (fun t => ‖h t‖) (volume.restrict (Ioc 0 T)) :=
    (show Integrable h (volume.restrict (Ioc 0 T)) from hi).norm
  have hiShort : IntegrableOn (fun t => ‖h t‖) (Ioc 0 σ) volume :=
    (show IntegrableOn (fun t => ‖h t‖) (Ioc 0 T) volume from hiNorm).mono_set
      (fun _ ht => ⟨ht.1, ht.2.trans hσT⟩)
  have hiLong : IntegrableOn (fun t => ‖h t‖) (Ioc σ T) volume :=
    (show IntegrableOn (fun t => ‖h t‖) (Ioc 0 T) volume from hiNorm).mono_set
      (fun _ ht => ⟨hσ.trans ht.1, ht.2⟩)

  have hExp : -1 < α / 2 - 1 := by linarith only [hα]
  have hHalf : 0 < α / 2 := div_pos hα (by norm_num)
  have hPower :
      (∫ t in Ioc (0 : ℝ) σ, t ^ (α / 2 - 1) ∂volume) =
        σ ^ (α / 2) / (α / 2) := by
    rw [← intervalIntegral.integral_of_le hσ.le, integral_rpow (Or.inl hExp),
      show α / 2 - 1 + 1 = α / 2 by ring, Real.zero_rpow hHalf.ne', sub_zero]
  have hPowerInt : Integrable (fun t : ℝ => t ^ (α / 2 - 1))
      (volume.restrict (Ioc 0 σ)) := by
    by_contra hn
    rw [integral_undef hn] at hPower
    exact (ne_of_gt (div_pos (Real.rpow_pos_of_pos hσ _) hHalf)) hPower.symm
  have hShortBound :
      (∫ t in Ioc 0 σ, ‖h t‖ ∂volume) ≤ M * (σ ^ (α / 2) / (α / 2)) := by
    have hle := integral_mono_ae hiShort (hPowerInt.const_mul M) hshort
    simpa only [integral_const_mul, hPower] using hle

  have hNormNonneg : 0 ≤ᵐ[volume.restrict (Ioc σ T)] (fun t => ‖h t‖) :=
    Filter.Eventually.of_forall fun t => norm_nonneg (h t)
  have hLongOfReal :
      ENNReal.ofReal (∫ t in Ioc σ T, ‖h t‖ ∂volume) ≤ (B : ℝ≥0∞) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiLong hNormNonneg]
    exact hlong
  have hLongNonneg : 0 ≤ (∫ t in Ioc σ T, ‖h t‖ ∂volume) :=
    integral_nonneg fun t => norm_nonneg (h t)
  have hLongBound : (∫ t in Ioc σ T, ‖h t‖ ∂volume) ≤ (B : ℝ) := by
    simpa [ENNReal.toReal_ofReal hLongNonneg] using
      (ENNReal.toReal_mono (by simp : (B : ℝ≥0∞) ≠ ⊤) hLongOfReal)

  have hSplit : Ioc (0 : ℝ) σ ∪ Ioc σ T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc hσ.le hσT
  have hDisjoint : Disjoint (Ioc (0 : ℝ) σ) (Ioc σ T) :=
    Set.disjoint_left.2 fun _ hs hl => (not_lt_of_ge hs.2) hl.1
  rw [← hSplit, setIntegral_union hDisjoint measurableSet_Ioc hiShort hiLong]
  exact add_le_add hShortBound hLongBound

end Schauder
