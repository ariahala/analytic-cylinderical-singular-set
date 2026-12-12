import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAreaCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonGlobalFirstVariation

/-! # Stationarity on a partition subordinate to precompact angular charts -/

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

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- A finite measurable partition of a regular slice patch computes the same
first-variation integral on any choice of chart pieces. -/
theorem sum_chartVariations_eq_zero_of_partition (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {ι : Type*} [Fintype ι] (i : ι → Fin A.count) (J : ι → Set (Vec (k+n)))
    (hJ : ∀ j, MeasurableSet (J j)) (hsub : ∀ j, J j ⊆ simonEuclideanChartSource A n τ hk (i j))
    (hdis : Pairwise (Function.onFun Disjoint fun j => P.euclideanLinkChart hk (i j) '' J j))
    {B : Set (Point n)} (hcov : (⋃ j, P.euclideanLinkChart hk (i j) '' J j) = P.ambientPatch B)
    (V : Fin A.count → Vec (k+n) → Vec (d+n)) (X : Vec (d+n) → Vec (d+n))
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hmatch : ∀ i, EqOn (X ∘ P.euclideanLinkChart hk i) (V i) (simonEuclideanChartSource A n τ hk i))
    (hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B) :
    ∑ j, ∫ x in J j, fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (i j)) x)
      (fderiv ℝ (V (i j)) x) = 0 := by
  let f := P.euclideanLinkChart hk
  let g (y : Vec (d+n)) := LinearMap.trace ℝ (Vec (d+n))
    (((fderiv ℝ X y).comp (tangentProjection (weight M).support y)).toLinearMap)
  have hreg : P.ambientPatch B ⊆ regularSet (k+n) (weight M).support := by
    rintro y ⟨z,_,rfl⟩
    exact P.ambientParametrization_mem_regular z
  obtain ⟨hint,hzero⟩ := hM.firstVariation_regularPatch hreg X hX hc hloc
  have himage (j) : MeasurableSet ((f (i j)) '' J j) := by
    obtain ⟨_,_,_,hi,hs,_⟩ := E.euclideanSupportChart_properties hk p₀ (i j)
    exact (hJ j).image_of_continuousOn_injOn (hs.continuousOn.mono (hsub j)) (hi.mono (hsub j))
  have hpart (j) : f (i j) '' J j ⊆ P.ambientPatch B := by
    rw [← hcov]
    exact subset_iUnion (fun j => f (i j) '' J j) j
  have hsum := integral_iUnion_fintype himage hdis (fun j => hint.mono_set (hpart j))
  rw [hcov] at hsum
  apply Eq.trans _ (hsum.symm.trans hzero)
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨_,ho,_,hi,hsm,hr⟩ := E.euclideanSupportChart_properties hk p₀ (i j)
  have harea := fun T hT ht => hausdorffArea_image_eq_withDensity_regularChartJacobian
    ho (hsm.of_le (by simp)) hi (fun x hx => (hr x hx).1) (B := T) hT ht
  refine Eq.trans (setIntegral_congr_fun (hJ j) ?_)
    (integral_image_eq_integral_regularChartJacobian_smul hsm.continuousOn hi
      harea (hJ j) (hsub j) g).symm
  intro x hx
  have hxU := hsub j hx
  have hg := P.mapsTo_euclideanLinkChart_regular hk (i j)
  have hs : ∀ᶠ y in 𝓝 x, f (i j) y ∈ (weight M).support :=
    mem_of_superset (ho.mem_nhds hxU) (fun z hz => (hg hz).choose)
  exact regularChartJacobian_variation_eq_tangentialDivergence
    ((hsm.contDiffAt (ho.mem_nhds hxU)).differentiableAt (by simp))
    (hr x hxU).1 hs (hg hxU) (hX.differentiable one_ne_zero _)
    ((hmatch (i j)).eventuallyEq_of_mem (ho.mem_nhds hxU))

/-- The stationary first variation computed on the actual finite precompact
chart cover, with velocity components in the parent chart coordinates. -/
theorem sum_precompactChartVariations_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (V : Fin A.count → Vec (k+n) → Vec (d+n)) (X : Vec (d+n) → Vec (d+n))
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hmatch : ∀ i, EqOn (X ∘ P.euclideanLinkChart hk i) (V i) (simonEuclideanChartSource A n τ hk i))
    (hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B) :
    ∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (D.index j)) x)
        (fderiv ℝ (V (D.index j)) x) = 0 :=
  E.sum_chartVariations_eq_zero_of_partition hM hk p₀ D.index (simonPrecompactIntegrationCell D hk B)
    (measurableSet_simonPrecompactIntegrationCell D hk hB)
    (fun _ _ hz => ⟨hsub hz.1,hz.2.1.1⟩) (E.pairwiseDisjoint_image_precompactIntegrationCell hk hsub)
    (P.iUnion_image_precompactIntegrationCell D hk hsub) V X hX hc hmatch hloc

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
