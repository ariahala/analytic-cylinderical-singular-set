import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceRemainderLocality

/-! # Locality of the physical tested Euler balance -/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- Replacing any background field by one that agrees near the base point
preserves the physical Euler balance against a fixed amplitude test. -/
theorem simonPhysicalTestedBalance_congr_germ (D : AnnularChartCover A) (hk : k = l + 1)
    {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
    {H H' : Point n → C(Γ, Vec d)} {p : Point n}
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ, Vec d)) :
    simonPhysicalTestedBalance A D v hk a b H w β η p =
      simonPhysicalTestedBalance A D v hk a' b' H' w β η p := by
  have hCoeff (c : Fin ((n + 1) + 1)) :
      simonPhysicalAmplitudeCoefficient A D v hk a b H w β η c =ᶠ[𝓝 p]
        simonPhysicalAmplitudeCoefficient A D v hk a' b' H' w β η c := by
    apply (simonPhysicalFieldJet_eventuallyEq (A := A) ha hb hH).mono
    intro q hq
    simp only [simonPhysicalAmplitudeCoefficient, simonPhysicalAmplitudeChartCoefficient, hq]
  simp only [simonPhysicalTestedBalance, dirDeriv, (hCoeff _).fderiv_eq, (hCoeff 0).eq_of_nhds]

end Schauder.Analyticity
