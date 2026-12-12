import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEmbeddedSupportChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularChart

/-! # Area and the stationary first variation in the physical Simon chart -/

namespace Schauder.Analyticity

open Metric Set MeasureTheory
open scoped ContDiff ENNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- Every point of the Euclidean chart source maps to the regular locus of the
original varifold support. -/
theorem SimonPhysicalSlice.mapsTo_euclideanLinkChart_regular
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) (i : Fin A.count) :
    MapsTo (P.euclideanLinkChart hk i) (simonEuclideanChartSource A n τ hk i)
      (regularSet (k+n) (weight M).support) := by
  intro z hz
  let x := simonEuclideanChartCoords n hk z
  exact P.ambientParametrization_mem_regular (⟨x.1,hz.1⟩,A.param i x.2)

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- On each measurable part of the selected physical chart its ambient
Hausdorff area equals the integral of the actual chart Gram Jacobian. -/
theorem hausdorffArea_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {B : Set (Vec (k+n))} (hB : MeasurableSet B) (hsub : B ⊆ simonEuclideanChartSource A n τ hk i) :
    hausdorffArea (k+n) (P.euclideanLinkChart hk i '' B) =
      ∫⁻ x in B, ENNReal.ofReal (regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)) := by
  obtain ⟨_,ho,_,hi,hs,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
  exact hausdorffArea_image_eq_lintegral_regularChartJacobian ho (hs.of_le (by simp)) hi
    (fun x hx => (hr x hx).1) hB hsub

/-- The weight of the given varifold on every Borel chart piece is the
Gram-density integral of this specific normalized slice. -/
theorem weight_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {B : Set (Vec (k+n))} (hB : MeasurableSet B) (hsub : B ⊆ simonEuclideanChartSource A n τ hk i) :
    weight M (P.euclideanLinkChart hk i '' B) =
      ∫⁻ x in B, ENNReal.ofReal (regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)) := by
  obtain ⟨_,_,_,hi,hs,_⟩ := E.euclideanSupportChart_properties hk p₀ i
  have hmeas := hB.image_of_continuousOn_injOn (hs.continuousOn.mono hsub) (hi.mono hsub)
  have hreg := ((P.mapsTo_euclideanLinkChart_regular hk i).mono hsub Subset.rfl).image_subset
  calc weight M (P.euclideanLinkChart hk i '' B) =
      ((hausdorffArea (k+n)).restrict (regularSet (k+n) (weight M).support)) (P.euclideanLinkChart hk i '' B) :=
        congrArg (fun m : Measure (Vec (d+n)) => m (P.euclideanLinkChart hk i '' B)) hM.weight_eq_regularArea
    _ = _ := by rw [Measure.restrict_apply hmeas,inter_eq_left.mpr hreg]
                exact E.hausdorffArea_euclideanLinkChart hk p₀ i hB hsub

/-- The area first variation of the solved Simon fields vanishes for ambient
tests supported on a chart piece, with the actual radial, axial and angular
directions all present in the Euclidean differential. -/
theorem firstVariation_euclideanLinkChart (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {B : Set (Vec (k+n))} (hB : MeasurableSet B) (hsub : B ⊆ simonEuclideanChartSource A n τ hk i)
    (X : Vec (d+n) → Vec (d+n)) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.euclideanLinkChart hk i '' B) :
    let f := P.euclideanLinkChart hk i
    (∫ x in B, deriv (fun t : ℝ => regularChartJacobian
      (fderiv ℝ (fun a => f a+t • X (f a)) x)) 0) = 0 := by
  obtain ⟨_,ho,_,hi,hs,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
  exact hM.integral_deriv_regularChartJacobian_eq_zero ho (hs.of_le (by simp)) hi
    (fun x hx => (hr x hx).1) (P.mapsTo_euclideanLinkChart_regular hk i) hB hsub X hX hc hloc

end SimonPhysicalSlice.EmbeddedRegularSlice

end Schauder.Analyticity
