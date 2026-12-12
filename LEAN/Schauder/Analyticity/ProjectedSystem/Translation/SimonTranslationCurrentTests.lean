import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationCurrent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Recovering the weak translation equation from stationarity -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

set_option cleanup.letToHave false in
/-- Integrability of true compactly supported chart variations gives integrability
of every tested current component. A cutoff coordinate test isolates that
component on the support of the original base test. -/
theorem integrableOn_translationCellFlux_mul_test (hk : k = l+1) (w : Vec d)
    {B : Set (Point n)} (hB : IsOpen B)
    (hInt : ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i, IntegrableOn (P.translationTestDensity hk w ψ i) (simonChartIntegrationCell A hk B i))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B)
    (i : Fin A.count) (j : Fin (n+1)) :
    IntegrableOn (fun z : Point n × Vec l =>
      dirDeriv (coordDir n j) φ z.1 * P.translationCellFlux hk w i j z) (B ×ˢ A.integrationCell i) := by
  let T := simonEuclideanChartCoords n hk
  let L := simonBaseCoordinate n j
  let a := dirDeriv (coordDir n j) φ
  obtain ⟨χ,hχ,_,h1,hχc,hχs⟩ := hc.isCompact.exists_contDiff_cutoff_eventuallyEq_one hB hs
  let ψ := fun p => χ p * L p
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul L.contDiff
  have hψs : tsupport ψ ⊆ tsupport χ := tsupport_mul_subset_left
  have hψc := hχc.of_isClosed_subset (isClosed_tsupport _) hψs
  have hcA : Continuous a :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcAs : HasCompactSupport a := hc.fderiv_apply (𝕜 := ℝ) (coordDir n j)
  obtain ⟨m,hm⟩ := hcAs.exists_bound_of_continuous hcA
  let u := fun z : Vec (k+n) => a (T z).1
  have huc : Continuous u := hcA.comp (continuous_fst.comp T.continuous)
  have haI : IntegrableOn (fun z => u z * P.translationTestDensity hk w ψ i z)
      (simonChartIntegrationCell A hk B i) :=
    (hInt ψ hψ hψc (hψs.trans hχs) i).bdd_mul huc.aestronglyMeasurable
      (Eventually.of_forall fun z => hm (T z).1)
  apply ((volumePreserving_simonEuclideanChartCoords n hk).integrableOn_comp_preimage
    T.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp
  apply haI.congr
  apply Eventually.of_forall
  intro z
  change u z * P.translationTestDensity hk w ψ i z = a (T z).1 * P.translationCellFlux hk w i j (T z)
  by_cases hz : (T z).1 ∈ tsupport φ
  · have hloc : ψ =ᶠ[𝓝 (T z).1] L := (h1 _ hz).mono fun p hp => by simp only [ψ, hp, one_mul]
    rw [translationTestDensity, fderiv_simonTranslationTest_eq_frameVariation hk w ψ j z hloc]
    simp only [translationCellFlux, T, ContinuousLinearEquiv.symm_apply_apply, u]
  · have ha : a (T z).1 = 0 := by
      change fderiv ℝ φ _ _ = 0
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
    simp only [u,ha,zero_mul]

/-- Stationarity on the angular chart cells gives the angularly integrated
translation equation for every smooth test compactly supported in the base. -/
theorem weightedTranslationCurrent_weak_of_chartVariations (hk : k = l+1) (w : Vec d)
    {B : Set (Point n)} (hB : IsOpen B)
    (hstat : ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∀ i, IntegrableOn (P.translationTestDensity hk w ψ i) (simonChartIntegrationCell A hk B i)) ∧
        (∑ i, ∫ z in simonChartIntegrationCell A hk B i, P.translationTestDensity hk w ψ i z) = 0)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    (∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.weightedTranslationCurrent hk w j p) = 0 := by
  rw [← P.sum_integral_translationTestDensity_eq hk w hB.measurableSet φ (hφ.differentiable (by simp))
    (P.integrableOn_translationCellFlux_mul_test hk w hB
      (fun ψ hψ hψc hψs => (hstat ψ hψ hψc hψs).1) φ hφ hc hs)]
  exact (hstat φ hφ hc hs).2

end SimonPhysicalSlice
end Schauder.Analyticity
