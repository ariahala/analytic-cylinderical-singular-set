import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationFullFlux
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorSlots

/-! # The angular moments of the degree-one area variation -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The constant label direction in column zero and the normalized
label-gradient directions in the remaining columns of the area covector. -/
def simonDegreeOneAmplitudeDirection (u : E) (c : Fin ((n + 1) + 1)) :
    SimonAreaFirstJet E n d l :=
  Fin.cases (simonAreaLabelSlot u)
    (fun j => simonAreaScaledLabelGradientSlot ((simonBaseCoordinate n j).smulRight u)) c

/-- The full degree-one area covector in an amplitude direction, integrated
on the angular cells. The external radial weight is omitted. -/
def simonWeakDegreeOneMoment (D : AnnularChartCover A) (v : E → NormalSection Γ)
    (hk : k = l + 1) (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (ξ : ι → SimonAreaFirstJet E n d l) (u : E) (c : Fin ((n + 1) + 1))
    (z : SimonFluxChartInputs D ι m) : ℝ :=
  ∑ i, ∫ x in simonPrecompactAngularCell D i, Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
    fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
      (chartBesselRealJet hm (Nat.cast_nonneg m) ξ (z i) x) (simonDegreeOneAmplitudeDirection u c)

end
end Schauder.Analyticity
