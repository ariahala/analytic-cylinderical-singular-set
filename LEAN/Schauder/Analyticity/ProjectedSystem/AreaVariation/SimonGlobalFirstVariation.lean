import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryIntrinsicVariation

/-! # The stationary area pairing across all angular charts of the physical slice -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- The source area variation of a realized velocity is exactly the ambient
varifold variation at each point of an immersed parametrization. -/
theorem regularChartJacobian_variation_eq_tangentialDivergence
    {a m : ℕ} {f V : Vec a → Vec m} {x : Vec a} {S : Set (Vec m)} {X : Vec m → Vec m}
    (hf : DifferentiableAt ℝ f x) (hi : Function.Injective (fderiv ℝ f x))
    (hs : ∀ᶠ z in 𝓝 x, f z ∈ S) (hr : f x ∈ regularSet a S)
    (hX : DifferentiableAt ℝ X (f x)) (hv : X ∘ f =ᶠ[𝓝 x] V) :
    fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x) =
      regularChartJacobian (fderiv ℝ f x) * LinearMap.trace ℝ (Vec m)
        (((fderiv ℝ X (f x)).comp (tangentProjection S (f x))).toLinearMap) := by
  rw [← hv.fderiv_eq, tangentProjection_eq_starProjection_of_regularImmersion
    (by simp [Vec] : Module.finrank ℝ (Vec a) = a) hf hi hs hr]
  exact (hasDerivAt_regularChartJacobian_variation f (X ∘ f) hf (hX.comp x hf) hi).unique
    (hasDerivAt_regularImmersionJacobian_ambientVariation hf hi X hX)

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The first-variation pairing vanishes after summing over disjoint angular
cells. The same ambient extension is tested across every link chart, so the
velocity may be supported on the entire link. -/
theorem chartVariations_integrable_sum_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (V : Fin A.count → Vec (k+n) → Vec (d+n)) (X : Vec (d+n) → Vec (d+n))
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hmatch : ∀ i, EqOn (X ∘ P.euclideanLinkChart hk i) (V i) (simonEuclideanChartSource A n τ hk i))
    (hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B) :
    (∀ i, IntegrableOn (fun x => fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)
      (fderiv ℝ (V i) x)) (simonChartIntegrationCell A hk B i)) ∧
    ∑ i, ∫ x in simonChartIntegrationCell A hk B i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x) (fderiv ℝ (V i) x) = 0 := by
  let f := P.euclideanLinkChart hk
  let U := simonEuclideanChartSource A n τ hk
  let J := simonChartIntegrationCell A hk B
  let g (y : Vec (d+n)) := LinearMap.trace ℝ (Vec (d+n))
    (((fderiv ℝ X y).comp (tangentProjection (weight M).support y)).toLinearMap)
  have hreg : P.ambientPatch B ⊆ regularSet (k+n) (weight M).support := by
    rintro y ⟨z,_,rfl⟩
    exact P.ambientParametrization_mem_regular z
  obtain ⟨hint,hzero⟩ := hM.firstVariation_regularPatch hreg X hX hc hloc
  have hcov := P.iUnion_image_chartIntegrationCell hk hsub
  have hpart (i) : f i '' J i ⊆ P.ambientPatch B := by
    rw [← hcov]
    exact subset_iUnion (fun j => P.euclideanLinkChart hk j '' simonChartIntegrationCell A hk B j) i
  have himg (i) := E.measurableSet_image_chartIntegrationCell hk p₀ hB hsub i
  have hdis := E.pairwiseDisjoint_image_chartIntegrationCell hk hsub
  have hsum := integral_iUnion_fintype himg hdis (fun i => hint.mono_set (hpart i))
  rw [hcov] at hsum
  let val (i : Fin A.count) (x : Vec (k+n)) := fderiv ℝ regularChartJacobian
    (fderiv ℝ (f i) x) (fderiv ℝ (V i) x)
  have hcell (i) : IntegrableOn (val i) (J i) ∧ (∫ x in J i, val i x) = ∫ y in f i '' J i, g y ∂(hausdorffArea (k+n)) := by
    have hJ := measurableSet_simonChartIntegrationCell A hk hB i
    have hJU := simonChartIntegrationCell_subset_source A hk hsub i
    obtain ⟨_,ho,_,hi,hsm,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
    have harea := fun T hT ht => hausdorffArea_image_eq_withDensity_regularChartJacobian
      ho (hsm.of_le (by simp)) hi (fun x hx => (hr x hx).1) (B := T) hT ht
    have hval : EqOn (val i) (fun x => regularChartJacobian (fderiv ℝ (f i) x) • g (f i x)) (J i) := by
      intro x hx
      have hxU := hJU hx
      have hg := P.mapsTo_euclideanLinkChart_regular hk i
      have hs : ∀ᶠ y in 𝓝 x, f i y ∈ (weight M).support :=
        mem_of_superset (ho.mem_nhds hxU) (fun z hz => (hg hz).choose)
      exact regularChartJacobian_variation_eq_tangentialDivergence
        ((hsm.contDiffAt (ho.mem_nhds hxU)).differentiableAt (by simp))
        (hr x hxU).1 hs (hg hxU) (hX.differentiable one_ne_zero _) ((hmatch i).eventuallyEq_of_mem (ho.mem_nhds hxU))
    have hInt := (integrableOn_image_iff_integrableOn_regularChartJacobian_smul hsm.continuousOn hi
      harea hJ hJU g).mp (hint.mono_set (hpart i))
    exact ⟨hInt.congr_fun hval.symm hJ, (setIntegral_congr_fun hJ hval).trans
      (integral_image_eq_integral_regularChartJacobian_smul hsm.continuousOn hi harea hJ hJU g).symm⟩
  exact ⟨fun i => (hcell i).1,(Finset.sum_congr rfl (fun i _ => (hcell i).2)).trans (hsum.symm.trans hzero)⟩

/-- The sum of the chart first variations is zero over the full angular patch. -/
theorem sum_chartVariations_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (V : Fin A.count → Vec (k+n) → Vec (d+n)) (X : Vec (d+n) → Vec (d+n))
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hmatch : ∀ i, EqOn (X ∘ P.euclideanLinkChart hk i) (V i) (simonEuclideanChartSource A n τ hk i))
    (hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B) :
    ∑ i, ∫ x in simonChartIntegrationCell A hk B i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x) (fderiv ℝ (V i) x) = 0 := (E.chartVariations_integrable_sum_eq_zero hM hk p₀ hB hsub V X hX hc hmatch hloc).2

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
