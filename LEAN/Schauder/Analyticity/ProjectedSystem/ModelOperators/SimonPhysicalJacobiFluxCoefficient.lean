import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiAmplitude
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral

/-! # Angular coefficients of scalar-amplitude physical variations -/

namespace Schauder.Analyticity

open MeasureTheory
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)}

/-- Weighted chart source (index zero) or flux (successor index), evaluated on
the six independent jets of the physical trial. -/
def simonPhysicalAmplitudeChartCoefficient (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d)) (c : Fin ((n+1)+1))
    (i : Fin A.count) (p : Point n) (x : Vec l) : ℝ :=
  let Q := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) (simonPhysicalFieldJet A a b H p i x)
  (p.1^(k-1) * Real.sqrt (linkChartMetric (A.param i) x).det) * Q
    (Fin.cases (simonAmplitudeValueJet A β η p i x)
      (fun j => simonAmplitudeGradientJet A w β η p i x (simonBaseCoordinate n j)) c)

/-- Integrating the actual scalar-amplitude source and flux on the finite angular
partition gives scalar coefficients on the physical base. -/
def simonPhysicalAmplitudeCoefficient (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d)) (c : Fin ((n+1)+1)) (p : Point n) : ℝ :=
  ∑ j, ∫ x in simonPrecompactAngularCell D j,
    simonPhysicalAmplitudeChartCoefficient A v hk a b H w β η c (D.index j) p x

end
end Schauder.Analyticity
