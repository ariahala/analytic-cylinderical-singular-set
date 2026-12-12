import Schauder.PDE.Heat.Convolution.HeatGradientSourceSegmentIntegral
import Schauder.PDE.Heat.Convolution.BoundedSourceKernelIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling

namespace Schauder

open MeasureTheory MeasureTheory.Measure

/-- A scalar-source convolution averaged over a unit parameter interval is
bounded by the source bound times the spatial L¹ norm of the kernel. -/
theorem norm_integral_scalarSource_segment_le_kernelMoment
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (x v : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → F) (M : ℝ)
    (hK : Integrable K) (hS : StronglyMeasurable S)
    (hM : 0 ≤ M) (hSM : ∀ z, ‖S z‖ ≤ M) :
    ‖∫ s in Set.Icc (0 : ℝ) 1,
        (∫ z : EuclideanSpace ℝ (Fin d), K (x + s • v - z) • S z)‖ ≤
      M * (∫ z : EuclideanSpace ℝ (Fin d), ‖K z‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let G (s : ℝ) : F := ∫ z : E, K (x + s • v - z) • S z
  let C : ℝ := M * (∫ z : E, ‖K z‖)
  have hG_bound (s : ℝ) : ‖G s‖ ≤ C := by
    let p : E := x + s • v
    let φ (z : E) : E := p - z
    have hφ_meas : Measurable φ := measurable_const.sub measurable_id
    have hφ_inv : Function.Involutive φ := by
      intro z
      change p - (p - z) = z
      exact sub_sub_cancel p z
    let e : E ≃ᵐ E :=
      { toEquiv :=
          { toFun := φ
            invFun := φ
            left_inv := hφ_inv
            right_inv := hφ_inv }
        measurable_toFun := hφ_meas
        measurable_invFun := hφ_meas }
    have hφ_emb : MeasurableEmbedding φ := by
      change MeasurableEmbedding (e : E → E)
      exact e.measurableEmbedding
    have hφ_pres :
        MeasurePreserving φ (volume : Measure E) (volume : Measure E) := by
      simpa only [φ, Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left (volume : Measure E) p).comp
          (measurePreserving_neg (volume : Measure E))
    have hK_map : Integrable K (Measure.map φ (volume : Measure E)) := by
      rw [hφ_pres.map_eq]
      exact hK
    have hKφ : Integrable (fun z => K (φ z)) (volume : Measure E) :=
      (integrable_map_measure hK_map.aestronglyMeasurable hφ_meas.aemeasurable).mp hK_map
    have hnorm :
        (∫ z : E, ‖K (φ z)‖) = ∫ z : E, ‖K z‖ :=
      hφ_pres.integral_comp hφ_emb (fun z => ‖K z‖)
    obtain ⟨_, hbound⟩ :=
      integrable_and_norm_integral_smul_le_of_ae_bound
        hKφ hS.aestronglyMeasurable (Filter.Eventually.of_forall hSM)
    change ‖∫ z : E, K (φ z) • S z‖ ≤ C
    calc
      _ ≤ (∫ z : E, ‖K (φ z)‖) * M := hbound
      _ = C := by rw [hnorm, mul_comm]
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ : μ Set.univ = 1 := by
    change volume.restrict (Set.Icc (0 : ℝ) 1) Set.univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  change ‖∫ s, G s ∂μ‖ ≤ C
  by_cases hG : Integrable G μ
  · have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
    calc
      ‖∫ s, G s ∂μ‖ ≤ ∫ s, ‖G s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, C ∂μ :=
        integral_mono_ae hG.norm hconst (Filter.Eventually.of_forall hG_bound)
      _ = C := by
        rw [integral_const]
        change (μ Set.univ).toReal • C = C
        rw [hμ, ENNReal.toReal_one, one_smul]
  · rw [integral_undef hG, norm_zero]
    exact mul_nonneg hM (integral_nonneg fun z => norm_nonneg (K z))

end Schauder
