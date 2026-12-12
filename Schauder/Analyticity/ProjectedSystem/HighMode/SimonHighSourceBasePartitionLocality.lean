import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceRemainderLocality
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint

/-! # Locality of the high base Taylor moment on the smooth partition -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
  {H H' : Point n → C(Γ, Vec d)} {p : Point n}

/-- A compact trial agreeing with a local trial near the base point gives the
same normalized base Taylor formula and integrable partition moments. -/
theorem simonHighBaseTaylorPartition_of_germ (D : AnnularChartCover A) (hk : k = l + 1)
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H') (η : SmoothNormalSection A) :
    let B (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d)) :=
      simonHighEulerBaseAmplitude A D v hk a b H p η
    let G (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
        (i : Fin D.count) (x : Vec l) :=
      let θ := A.param (D.index i) x
      D.angularAdjointPartition i θ *
        simonHighBaseDivergenceRemainder v hk a b H p (D.index i) x (η.val θ).val
    (B a b H 1 - B a b H 0 - deriv (B a b H) 0 =
      ∑ i, ∫ x in ball (D.center i) (D.radius i), G a b H i x) →
    (∀ i, IntegrableOn (G a b H i) (ball (D.center i) (D.radius i))) →
    (B a' b' H' 1 - B a' b' H' 0 - deriv (B a' b' H') 0 =
      ∑ i, ∫ x in ball (D.center i) (D.radius i), G a' b' H' i x) ∧
    ∀ i, IntegrableOn (G a' b' H' i) (ball (D.center i) (D.radius i)) := by
  intro B G hB hI
  have hAmp : B a b H = B a' b' H' :=
    (simonHighEulerAmplitudeComponents_congr_germ (v := v) D hk ha hb hH η).1
  have hIntegrand : G a b H = G a' b' H' := by
    funext i x
    dsimp only [G]
    rw [simonHighBaseDivergenceRemainder_congr_germ (v := v) hk ha hb hH]
  simpa only [hAmp, hIntegrand] using And.intro hB hI

end
end Schauder.Analyticity
