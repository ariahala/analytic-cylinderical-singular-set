import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-!
# Spinal rescaling of cylinder integrals
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped Pointwise

/-- Pull back a cylinder integral by spinal rescaling. If the integrand vanishes
on the rest of the larger cylinder, that cylinder can be used after rescaling. -/
theorem setIntegral_spineRescale_eq_of_eq_zero {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S) (g : Point n → ℝ)
    (hg : ∀ q ∈ cylinder n S, q ∉ spineRescale y₀ ρ '' cylinder n R → g q = 0) :
    (∫ p in cylinder n R, g (spineRescale y₀ ρ p)) =
      (ρ ^ (n + 1))⁻¹ * ∫ q in cylinder n S, g q := by
  letI : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let a : Point n := (0, y₀)
  have hrescale (p : Point n) : a + ρ • p = spineRescale y₀ ρ p := by
    apply Prod.ext
    · change 0 + ρ * p.1 = ρ * p.1
      exact zero_add _
    · rfl
  have himage : (fun q : Point n => a + q) '' (ρ • cylinder n R) =
      spineRescale y₀ ρ '' cylinder n R := by
    rw [← image_smul, image_image]
    simp only [hrescale]
  have htranslate : (∫ q in ρ • cylinder n R, g (a + q)) =
      ∫ q in spineRescale y₀ ρ '' cylinder n R, g q := by
    rw [← himage]
    exact ((measurePreserving_add_left (volume : Measure (Point n)) a).setIntegral_image_emb
      (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding g _).symm
  have hdim : Module.finrank ℝ (Point n) = n + 1 := by
    change Module.finrank ℝ (ℝ × Vec n) = n + 1
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, Nat.add_comm]
  have hS : MeasurableSet (cylinder n S) := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hsubset : spineRescale y₀ ρ '' cylinder n R ⊆ cylinder n S :=
    (mapsTo_spineRescale_cylinder y₀ hρ hfit).image_subset
  have hrestrict : (∫ q in spineRescale y₀ ρ '' cylinder n R, g q) =
      ∫ q in cylinder n S, g q :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsubset
      (fun q hq => hg q hq.1 hq.2)).symm
  calc
    (∫ p in cylinder n R, g (spineRescale y₀ ρ p)) =
        ∫ p in cylinder n R, g (a + ρ • p) := by simp only [hrescale]
    _ = (ρ ^ (n + 1))⁻¹ * ∫ q in ρ • cylinder n R, g (a + q) := by
      simpa only [hdim, smul_eq_mul] using
        Measure.setIntegral_comp_smul_of_pos (volume : Measure (Point n))
          (fun q => g (a + q)) (cylinder n R) hρ
    _ = _ := by rw [htranslate, hrestrict]

end Schauder.Analyticity
