import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaVariationIntegral

/-! # Intrinsic variations of the area of a smooth chart of a stationary surface -/

namespace Schauder.Analyticity

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {N D : ℕ} {Ω : Set (Vec N)} {M : VarifoldMeasure D} {f V : Vec N → Vec D}

/-- An ambient test realizing a parametrized velocity gives the unprojected
weak Euler–Lagrange equation with the true Fréchet derivative of the area
density in the direction of the spatial derivative of that velocity. -/
theorem IsMultiplicityOneStationary.weakVariation_of_ambientExtension
    (hM : IsMultiplicityOneStationary N M) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hi : InjOn f Ω) (hrank : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hreg : MapsTo f Ω (regularSet N (weight M).support)) (hV : DifferentiableOn ℝ V Ω)
    (X : Vec D → Vec D) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hXV : EqOn (X ∘ f) V Ω) (hloc : regularSet N (weight M).support ∩ tsupport X ⊆ f '' Ω) :
    (∫ x in Ω, fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) = 0 := by
  apply Eq.trans _ (hM.integral_deriv_regularChartJacobian_eq_zero hΩ hf hi hrank hreg
    hΩ.measurableSet Subset.rfl X hX hc hloc)
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  have h := hXV.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  have heq (t : ℝ) :
      fderiv ℝ (fun a => f a+t • X (f a)) x = fderiv ℝ (fun a => f a+t • V a) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h] with a ha
    rw [show X (f a) = V a from ha]
  simp only [heq]
  exact (hasDerivAt_regularChartJacobian_variation f V ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hV x hx).differentiableAt (hΩ.mem_nhds hx)) (hrank x hx)).deriv.symm

/-- Arbitrary compactly supported smooth source variations give zero first
variation in a regular support chart. The ambient extension is constructed. -/
theorem IsMultiplicityOneStationary.weakVariation_regularSupportChart
    (hM : IsMultiplicityOneStationary N M)
    (e : OpenPartialHomeomorph (Vec N) (weight M).support)
    (he : EqOn (fun a => (e a).val) f e.source)
    (hf : ContDiffOn ℝ ∞ f e.source) (hrank : ∀ x ∈ e.source, Function.Injective (fderiv ℝ f x))
    (hV : ContDiffOn ℝ ∞ V e.source) (hc : HasCompactSupport V) (hs : tsupport V ⊆ e.source) :
    (∫ x in e.source, fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) = 0 := by
  let g := fun a => (e a).val
  have hg : ContDiffOn ℝ ∞ g e.source := hf.congr he
  have hrg (x) (hx : x ∈ e.source) : Function.Injective (fderiv ℝ g x) := by
    rw [(he.eventuallyEq_of_mem (e.open_source.mem_nhds hx)).fderiv_eq]
    exact hrank x hx
  have hreg : MapsTo f e.source (regularSet N (weight M).support) := by
    intro x hx
    rw [← he hx]
    exact ⟨(e x).property,e,e.map_source hx,fun _ => hg.of_le (by simp),hrg⟩
  have hi : InjOn f e.source :=
    (Subtype.val_injective.injOn.comp e.injOn (mapsTo_univ _ _)).congr he
  obtain ⟨X,hX,hcX,hXV,_,hXS⟩ := exists_smooth_ambient_variation e hg hrg hV hc hs isOpen_univ (subset_univ _)
  apply hM.weakVariation_of_ambientExtension e.open_source (hf.of_le (by simp)) hi hrank hreg
    (hV.differentiableOn (by simp)) X (hX.of_le (by simp)) hcX
  · intro a ha
    change X (f a) = V a
    rw [← he ha]
    exact hXV ha
  · rintro y ⟨hy,hXt⟩
    obtain ⟨a,ha,hya⟩ := hXS ⟨hXt,hy.choose⟩
    exact ⟨a,ha,(he ha).symm.trans hya⟩

/-- The relative area of the full deformed chart has derivative zero for
every smooth compactly supported intrinsic velocity, including charts with
infinite undeformed area. -/
theorem IsMultiplicityOneStationary.hasDerivAt_relativeArea_regularSupportChart
    (hM : IsMultiplicityOneStationary N M)
    (e : OpenPartialHomeomorph (Vec N) (weight M).support)
    (he : EqOn (fun a => (e a).val) f e.source)
    (hf : ContDiffOn ℝ ∞ f e.source) (hrank : ∀ x ∈ e.source, Function.Injective (fderiv ℝ f x))
    (hV : ContDiffOn ℝ ∞ V e.source) (hc : HasCompactSupport V) (hs : tsupport V ⊆ e.source) :
    HasDerivAt (fun t : ℝ => ∫ x in e.source, regularChartJacobian
      (fderiv ℝ (fun a => f a+t • V a) x) - regularChartJacobian (fderiv ℝ f x)) 0 0 := by
  apply (hasDerivAt_integral_regularChartJacobian_difference f V e.open_source.measurableSet
    hc hs inter_subset_left (fun x hx => (hf.contDiffAt (e.open_source.mem_nhds (hs hx))).of_le (by simp))
    (fun x hx => (hV.contDiffAt (e.open_source.mem_nhds (hs hx))).of_le (by simp))
    (fun x hx => hrank x (hs hx))).congr_deriv
  exact hM.weakVariation_regularSupportChart e he hf hrank hV hc hs

end Schauder.Analyticity
