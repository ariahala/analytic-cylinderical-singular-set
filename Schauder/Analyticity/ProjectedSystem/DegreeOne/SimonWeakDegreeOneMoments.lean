import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneMomentCore
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighEulerMoments

/-! # Analytic moments of the degree-one area covector -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module
open scoped BesselPotentialSpace

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {ι : Type*} [Fintype ι]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

/-- One Sobolev jet ball gives analytic moments for all degree-one test
vectors and every source and current column. On represented real chart jets
these moments are the integrals of the geometric area covector. -/
theorem HasSimonGaugeModelGeometry.exists_weakDegreeOneMoments_on_ball
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2 * (m : ℝ)) (ξ : ι → 𝒥) :
    ∃ δ > (0 : ℝ), ∀ u : linkDegreeOneSubspace A k,
      ∃ M : Fin ((n + 1) + 1) → SimonFluxChartInputs D ι m → ℝ,
        (∀ c, AnalyticOnNhd ℝ (M c) (ball 0 δ)) ∧
        ∀ c z Z, ‖z‖ < δ → RepresentsTranslationJet D hm ξ z Z →
          M c z = simonWeakDegreeOneMoment D v hk hm ξ u c z := by
  obtain ⟨δ, hδ, hTested⟩ := hg.exists_analytic_testedAreaMoment chart D hk hmin hint hm ξ
  refine ⟨δ, hδ, fun u => ?_⟩
  let direction (c : Fin ((n + 1) + 1)) : 𝒥 := simonDegreeOneAmplitudeDirection u c
  choose M hM hRep using fun c : Fin ((n + 1) + 1) =>
    hTested (fun _ _ => direction c) (fun _ => continuousOn_const)
  refine ⟨M, hM, fun c z Z hz hZ => (hRep c z Z hz hZ).trans ?_⟩
  unfold simonWeakDegreeOneMoment
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  have hJet := (hZ i x (simonPrecompactAngularCell_subset_closedBall D i hx)).2
  exact congrArg (fun j : 𝒥 => Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
    fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j (direction c)) hJet.symm

end
end Schauder.Analyticity
