import Schauder.Analyticity.ProjectedSystem.AreaVariation.AngularCurrentFubini
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonChartCoordinateVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaCells
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence

/-! # The angularly integrated translation current of the realized Simon slice -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- Variation of the chart area density when its base component is translated
by the test function in the fixed transverse direction `w`. -/
noncomputable def translationTestDensity (hk : k = l+1) (w : Vec d) (φ : Point n → ℝ)
    (i : Fin A.count) (z : Vec (k+n)) : ℝ :=
  fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z)
    (fderiv ℝ (simonTranslationTest hk w φ) z)

/-- The jth translation flux density in physical base and link chart coordinates.
Evaluation uses the unnormalized Euclidean chart differential. -/
noncomputable def translationCellFlux (hk : k = l+1) (w : Vec d) (i : Fin A.count)
    (j : Fin (n+1)) (z : Point n × Vec l) : ℝ :=
  fderiv ℝ regularChartJacobian
    (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm z))
    (simonTranslationFrameVariation hk w j)

/-- The flux over all link cells. This is the weighted current because the
radial power is part of the physical frame's Jacobian. -/
noncomputable def weightedTranslationCurrent (hk : k = l+1) (w : Vec d)
    (j : Fin (n+1)) (p : Point n) : ℝ :=
  ∑ i, ∫ a in A.integrationCell i, P.translationCellFlux hk w i j (p,a)

/-- Changing each physical chart to product coordinates sends the full
translation variation to a weak current on the physical base. -/
theorem sum_integral_translationTestDensity_eq_of_cells {I : Type*} [Fintype I]
    (idx : I → Fin A.count) (cell : I → Set (Vec l)) (hcellMeas : ∀ i, MeasurableSet (cell i))
    (hk : k = l+1) (w : Vec d)
    {B : Set (Point n)} (hB : MeasurableSet B) (φ : Point n → ℝ) (hφ : Differentiable ℝ φ)
    (hint : ∀ i j, IntegrableOn (fun z : Point n × Vec l =>
      dirDeriv (coordDir n j) φ z.1 * P.translationCellFlux hk w (idx i) j z) (B ×ˢ cell i)) :
    (∑ i, ∫ z in (simonEuclideanChartCoords n hk) ⁻¹' (B ×ˢ cell i), P.translationTestDensity hk w φ (idx i) z) =
      ∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * (∑ i, ∫ x in cell i, P.translationCellFlux hk w (idx i) j (p,x)) := by
  let T := simonEuclideanChartCoords n hk
  let G (i : I) := P.translationCellFlux hk w (idx i)
  let u (j : Fin (n+1)) := dirDeriv (coordDir n j) φ
  let g (i : I) (z : Point n × Vec l) := ∑ j, u j z.1 * G i j z
  have hcell (i) : (∫ z in (simonEuclideanChartCoords n hk) ⁻¹' (B ×ˢ cell i), P.translationTestDensity hk w φ (idx i) z) =
      ∫ z in B ×ˢ cell i, g i z := by
    calc
      _ = ∫ z in T ⁻¹' (B ×ˢ cell i), g i (T z) := by
        apply setIntegral_congr_fun ((hB.prod (hcellMeas i)).preimage T.continuous.measurable)
        intro z _
        simp only [translationTestDensity, fderiv_simonTranslationTest hk w φ z (hφ _), map_sum,
          map_smul, smul_eq_mul, g, u, G, translationCellFlux, T, ContinuousLinearEquiv.symm_apply_apply]
      _ = _ := (volumePreserving_simonEuclideanChartCoords n hk).setIntegral_preimage_emb
        T.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _
  calc
    _ = ∑ i, ∫ z in B ×ˢ cell i, g i z := Finset.sum_congr rfl fun i _ => hcell i
    _ = _ := sum_setIntegral_product_eq_setIntegral_angularCurrent (μ := volume) (ν := volume)
      B cell u G hint

/-- Changing each physical chart to product coordinates sends the full
translation variation to a weak current on the physical base. -/
theorem sum_integral_translationTestDensity_eq (hk : k = l+1) (w : Vec d)
    {B : Set (Point n)} (hB : MeasurableSet B) (φ : Point n → ℝ) (hφ : Differentiable ℝ φ)
    (hint : ∀ i j, IntegrableOn (fun z : Point n × Vec l =>
      dirDeriv (coordDir n j) φ z.1 * P.translationCellFlux hk w i j z) (B ×ˢ A.integrationCell i)) :
    (∑ i, ∫ z in simonChartIntegrationCell A hk B i, P.translationTestDensity hk w φ i z) =
      ∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.weightedTranslationCurrent hk w j p :=
  P.sum_integral_translationTestDensity_eq_of_cells id A.integrationCell A.measurableSet_integrationCell
    hk w hB φ hφ hint

/-- A weakly divergence-free weighted current satisfies its classical
divergence equation wherever its components are continuously differentiable. -/
theorem divergence_weightedTranslationCurrent_eq_zero_of_weak (hk : k = l+1) (w : Vec d)
    {B : Set (Point n)} (hB : IsOpen B)
    (hc : ∀ j, ContDiffOn ℝ 1 (P.weightedTranslationCurrent hk w j) B)
    (hweak : ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.weightedTranslationCurrent hk w j p) = 0) :
    ∀ p ∈ B, ∑ j, dirDeriv (coordDir n j) (P.weightedTranslationCurrent hk w j) p = 0 := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  exact sum_directionalDerivative_eq_of_weak_divergence (coordDir n) hB (P.weightedTranslationCurrent hk w) hc
    (fun _ => 0) continuousOn_const fun φ hφ hφc hs => by simpa [dirDeriv] using hweak φ hφ hφc hs

end SimonPhysicalSlice
end Schauder.Analyticity
