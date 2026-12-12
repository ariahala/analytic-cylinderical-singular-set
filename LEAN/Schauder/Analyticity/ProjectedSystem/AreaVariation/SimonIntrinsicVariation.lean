import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonStationaryChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryIntrinsicVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartEulerLagrange

/-! # The unprojected minimal surface equation for the normalized Simon slice -/

namespace Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice

open Set Metric MeasureTheory
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- Every smooth compactly supported parametrized velocity has zero area
variation on the actual Euclidean chart of the solved physical fields. -/
theorem weakVariation_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    (V : Vec (k+n) → Vec (d+n)) (hV : ContDiffOn ℝ ∞ V (simonEuclideanChartSource A n τ hk i))
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ simonEuclideanChartSource A n τ hk i) :
    let f := P.euclideanLinkChart hk i
    (∫ x in simonEuclideanChartSource A n τ hk i,
      fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) = 0 := by
  obtain ⟨hsrc,_,he,_,hf,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
  rw [← hsrc] at he hf hr hs hV ⊢
  exact hM.weakVariation_regularSupportChart _ he hf (fun x hx => (hr x hx).1) hV hc hs

/-- The relative area functional on the full physical chart is differentiable
at zero for every compactly supported source variation, with derivative zero. -/
theorem hasDerivAt_relativeArea_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    (V : Vec (k+n) → Vec (d+n)) (hV : ContDiffOn ℝ ∞ V (simonEuclideanChartSource A n τ hk i))
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ simonEuclideanChartSource A n τ hk i) :
    let f := P.euclideanLinkChart hk i
    HasDerivAt (fun t : ℝ => ∫ x in simonEuclideanChartSource A n τ hk i,
      regularChartJacobian (fderiv ℝ (fun a => f a+t • V a) x) -
        regularChartJacobian (fderiv ℝ f x)) 0 0 := by
  obtain ⟨hsrc,_,he,_,hf,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
  rw [← hsrc] at he hf hr hs hV ⊢
  exact hM.hasDerivAt_relativeArea_regularSupportChart _ he hf (fun x hx => (hr x hx).1) hV hc hs

/-- The normalized Simon chart satisfies the classical divergence-form area
system at every positive-radius point and in every ambient direction. -/
theorem eulerLagrange_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (j : Fin A.count)
    (x : Vec (k+n)) (hx : x ∈ simonEuclideanChartSource A n τ hk j) (w : Vec (d+n)) :
    let f := P.euclideanLinkChart hk j
    ∑ i, chartPartial i (fun y => fderiv ℝ regularChartJacobian (fderiv ℝ f y)
      (chartCoordinateVariation i w)) x = 0 := by
  obtain ⟨_,ho,_,_,hf,hr⟩ := E.euclideanSupportChart_properties hk p₀ j
  exact regularChartJacobian_eulerLagrange ho (hf.of_le (by simp)) (fun z hz => (hr z hz).1)
    (fun V hV hc hs => E.weakVariation_euclideanLinkChart hM hk p₀ j V hV.contDiffOn hc hs) x hx w

end Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice
