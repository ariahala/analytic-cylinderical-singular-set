import Schauder.PDE.Radial.Coordinates.FlatCartesianChart
import Schauder.PDE.Radial.Cutoff.FlatRadialLogCutoffGradientNorm
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffGradientL1

namespace Schauder

open Set Filter MeasureTheory
open scoped ContDiff

/-- The flat logarithmic cutoff has the product gradient's `L¹` bound on
the chart preimage of the product cylinder. -/
theorem integrableOn_and_integral_norm_le_flatRadialLogCutoff_gradient
    (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let e : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let P := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let flat : Vec (k + n) → ℝ := fun q => radialLogCutoff L ‖(e q).1‖
      IntegrableOn (fun q => ‖fderiv ℝ flat q‖) (e ⁻¹' P) ∧
        (∫ q in e ⁻¹' P, ‖fderiv ℝ flat q‖) ≤ C / L := by
  intro e P
  have hP : MeasurableSet P :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have he : MeasurePreserving e := (finAddEquivProd_volume_and_norm k n).1
  have heP : MeasurePreserving e (volume.restrict (e ⁻¹' P)) (volume.restrict P) :=
    he.restrict_preimage hP
  have hemb : MeasurableEmbedding e :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  obtain ⟨C, hC, hproduct⟩ := integrableOn_and_integral_norm_le_radialLogCutoff_gradient k n hk hn
  refine ⟨C, hC, ?_⟩
  intro L hL flat
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let χ : Vec k → ℝ := fun x => radialLogCutoff L ‖x‖
  let G : Vec k × Vec n → ℝ := fun p => ‖fderiv ℝ χ p.1‖
  let F : Vec (k + n) → ℝ := fun q => ‖fderiv ℝ flat q‖
  obtain ⟨hGi, hGbound⟩ :
      IntegrableOn G P ∧ (∫ p in P, G p) ≤ C / L := hproduct L hL
  have hGpull : IntegrableOn (G ∘ e) (e ⁻¹' P) :=
    (heP.integrable_comp_emb hemb).2 hGi
  have hGint : (∫ q in e ⁻¹' P, (G ∘ e) q) = ∫ p in P, G p :=
    heP.integral_comp hemb G
  have hχ : ContDiff ℝ 1 χ :=
    (contDiff_radialLogCutoff_norm k L hLpos).of_le (by simp)
  let proj : Vec (k + n) →L[ℝ] Vec k :=
    (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp e.toContinuousLinearMap
  have hflat : ContDiff ℝ 1 flat := hχ.comp proj.contDiff
  have hF : Continuous F := (hflat.continuous_fderiv (by norm_num)).norm
  have hdom : ∀ᵐ q ∂(volume.restrict (e ⁻¹' P)), F q ≤ (G ∘ e) q :=
    Eventually.of_forall fun q => norm_fderiv_flatRadialLogCutoff_le k n L hLpos q
  have hFi : IntegrableOn F (e ⁻¹' P) :=
    hGpull.mono' hF.aestronglyMeasurable (hdom.mono fun q hq => by
      have hq₀ : 0 ≤ F q := norm_nonneg _
      simpa only [Real.norm_of_nonneg hq₀] using hq)
  refine ⟨hFi, ?_⟩
  calc
    (∫ q in e ⁻¹' P, F q) ≤ ∫ q in e ⁻¹' P, (G ∘ e) q :=
      integral_mono_ae hFi hGpull hdom
    _ = ∫ p in P, G p := hGint
    _ ≤ C / L := hGbound

end Schauder
