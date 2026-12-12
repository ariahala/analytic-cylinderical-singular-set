import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaDensityChartInvariant
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelIntegratedSliceArea

/-! # Comparing the physical precompact cell sum with the model link atlas -/

namespace Schauder.Analyticity
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private sum_chartCellIntegral_eq_integral integrable_continuous_link from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

/-- A continuous scalar density with matching angular representatives has
the same signed integral in the precompact partition and the model atlas. -/
theorem sum_integral_precompactCell_eq_modelCell (D : AnnularChartCover A)
    (g : Fin A.count → Vec l → ℝ) (hg : ∀ i, ContinuousOn (g i) (A.param i).source)
    (hc : ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y → g i x = g j y) :
    (∑ i : Fin D.count, ∫ x in simonPrecompactAngularCell D i,
      Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * g (D.index i) x) =
      ∑ i : Fin A.count, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det * g i x := by
  let G := simonPrecompactAngularFunction D (fun i => g (D.index i))
  have he {i : Fin A.count} {x} (hx : x ∈ (A.param i).source) : G (A.param i x) = g i x :=
    simonPrecompactAngularFunction_param_of_compatible D g hc hx
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    obtain ⟨i,hi⟩ := A.covers θ
    let e := A.param i
    have hx := e.map_target hi
    have h := ((hg i).continuousAt (e.open_source.mem_nhds hx)).comp (e.symm.continuousAt hi)
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hi] with θ' hθ'
    exact (congrArg G (e.right_inv hθ')).symm.trans (he (e.map_target hθ'))
  rw [← integral_simonPrecompactAngularFunction D _ (fun i => hg (D.index i)),
    ← sum_chartCellIntegral_eq_integral A (integrable_continuous_link A hG)]
  apply Finset.sum_congr rfl
  intro i _
  exact setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx => congrArg (_ * ·) (he hx.1)

/-- Fubini and chart independence identify the signed weighted product-cell
sum with the radial integral of the original model cell sum. -/
theorem sum_integral_weightedPrecompactCell_eq_modelCell (D : AnnularChartCover A)
    (m : ℕ) (g : Fin A.count → Point n × Vec l → ℝ) {B K : Set (Point n)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hg : ∀ i, ContinuousOn (g i) (K ×ˢ (A.param i).source))
    (hc : ∀ p ∈ K, ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y → g i (p,x) = g j (p,y)) :
    (∑ i : Fin D.count, ∫ z in B ×ˢ simonPrecompactAngularCell D i,
      z.1.1^m * (Real.sqrt (linkChartMetric (A.param (D.index i)) z.2).det * g (D.index i) z)) =
      ∫ p in B, p.1^m * ∑ i : Fin A.count, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det * g i (p,x) := by
  let f (i : Fin A.count) (z : Point n × Vec l) :=
    z.1.1^m * (Real.sqrt (linkChartMetric (A.param i) z.2).det * g i z)
  have hi (i : Fin D.count) : IntegrableOn (f (D.index i)) (B ×ˢ simonPrecompactAngularCell D i) := by
    apply integrableOn_simonPrecompactAngularCell D i hBK hK
    apply ((continuous_fst.comp continuous_fst).pow m).continuousOn.mul
    apply ContinuousOn.mul _ (hg _)
    exact (A.continuousOn_chartDensity _).comp continuous_snd.continuousOn fun _ hz => hz.2
  have hf (i : Fin D.count) : IntegrableOn (fun p => ∫ x in simonPrecompactAngularCell D i, f (D.index i) (p,x)) B := by
    have h := hi i
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
    exact h.integral_prod_left
  change (∑ i, ∫ z in B ×ˢ simonPrecompactAngularCell D i, f (D.index i) z) = _
  calc
    _ = ∑ i, ∫ p in B, ∫ x in simonPrecompactAngularCell D i, f (D.index i) (p,x) :=
      Finset.sum_congr rfl fun i _ => setIntegral_prod _ (hi i)
    _ = ∫ p in B, ∑ i, ∫ x in simonPrecompactAngularCell D i, f (D.index i) (p,x) :=
      (integral_finsetSum _ fun i _ => hf i).symm
    _ = _ := by
      apply setIntegral_congr_fun hB
      intro p hp
      simp only [f, integral_const_mul, ← Finset.mul_sum]
      apply congrArg (p.1^m * ·)
      exact sum_integral_precompactCell_eq_modelCell D _ (fun i =>
        (hg i).comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hBK hp,hx⟩) (hc p (hBK hp))

end
end Schauder.Analyticity
