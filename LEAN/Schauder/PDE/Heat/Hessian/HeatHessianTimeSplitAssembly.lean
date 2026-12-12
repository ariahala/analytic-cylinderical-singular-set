import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeUpperIntegral
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open MeasureTheory Set
open scoped ENNReal

/-- Assemble short- and long-time norm bounds, allowing the long-time bound
to be given as a lower Lebesgue integral. -/
theorem integrableOn_heat_increment_of_split_time_bounds
    {E : Type*} [NormedAddCommGroup E] {τ T S L : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (H : ℝ → E)
    (hshort : IntegrableOn H (Set.Ioc 0 τ))
    (hshortBound : (∫ t in Set.Ioc 0 τ, ‖H t‖) ≤ S)
    (hlongMeas : AEStronglyMeasurable H (volume.restrict (Set.Ioc τ T)))
    (hL : 0 ≤ L)
    (hlongBound : (∫⁻ t in Set.Ioc τ T, ENNReal.ofReal ‖H t‖) ≤ ENNReal.ofReal L) :
    IntegrableOn H (Set.Ioc 0 T) ∧ (∫ t in Set.Ioc 0 T, ‖H t‖) ≤ S + L := by
  let μ := (volume : Measure ℝ).restrict (Ioc τ T)
  have hfinite : HasFiniteIntegral H μ :=
    (hasFiniteIntegral_iff_norm H).2 (hlongBound.trans_lt ENNReal.ofReal_lt_top)
  have hlong : Integrable H μ := ⟨hlongMeas, hfinite⟩
  have hlongNorm : Integrable (fun t => ‖H t‖) μ := hlong.norm
  have hnonneg : 0 ≤ᵐ[μ] (fun t => ‖H t‖) :=
    Filter.Eventually.of_forall fun t => norm_nonneg (H t)
  have hlongReal : (∫ t in Ioc τ T, ‖H t‖) ≤ L := by
    apply (ENNReal.ofReal_le_ofReal_iff hL).1
    change ENNReal.ofReal (∫ t, ‖H t‖ ∂μ) ≤ ENNReal.ofReal L
    rw [ofReal_integral_eq_lintegral_ofReal hlongNorm hnonneg]
    exact hlongBound

  have hsplit : Ioc (0 : ℝ) τ ∪ Ioc τ T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc hτ hτT
  have hdisjoint : Disjoint (Ioc (0 : ℝ) τ) (Ioc τ T) :=
    Set.disjoint_left.2 fun _ hs hl => (not_lt_of_ge hs.2) hl.1
  have hshortInt : Integrable H (volume.restrict (Ioc 0 τ)) := hshort
  have hlongOn : IntegrableOn H (Ioc τ T) := hlong
  rw [← hsplit]
  refine ⟨hshort.union hlongOn, ?_⟩
  rw [setIntegral_union hdisjoint measurableSet_Ioc hshortInt.norm hlongNorm]
  exact add_le_add hshortBound hlongReal

end Schauder
