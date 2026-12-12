import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceBound

/-! # The angular Taylor flux of the high Euler balance -/

namespace Schauder.Analyticity

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The volume-weighted covariant angular flux with its affine part removed. -/
def simonHighAngularFluxRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (i : Fin A.count) (x : Vec l)
    (z : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    (a : Fin l) (b : Fin d) : ℝ :=
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  simonAngularFluxComponent A i x (J z - J 0 - fderiv ℝ J 0 z) a b

end
end Schauder.Analyticity
