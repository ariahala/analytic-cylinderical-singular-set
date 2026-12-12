import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFlux
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxFamilyAgreement

/-! # Angular flux for the family used by a given Simon gauge -/

namespace Schauder.Analyticity

open Set Filter Metric Module
open scoped BesselPotentialSpace NNReal Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set ↥(linkDegreeOneSubspace A k)}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

omit [CompactSpace Γ] in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 256 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 4 in
set_option cleanup.letToHave false in
/-- On the given gauge family, finitely many first-jet coordinates give genuine
angular flux representatives on a single cover. Their bounds also apply to
trial triples in the mixed norm. -/
theorem HasSimonGaugeModelGeometry.exists_angularFluxEstimate
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (chart : NormalizedLinkChart A k)
    (hk : k=l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (s : ℕ) (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    {ι : Type*} [Fintype ι] (ξ : ι → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l) :
    ∃ D : AnnularChartCover A, Nonempty (SimonAngularFluxEstimate D v hk hm ξ) := by
  let E := ↥(linkDegreeOneSubspace A k)
  let J := SimonAreaFirstJet E n d l
  let C := annularChartCover A
  let β : ℝ≥0 := 1/2
  have hβ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  obtain ⟨V,ρ,D,r,F,hρ,hv₀,_,hAlign,hr,hF,hEval⟩ :=
    exists_normalizedFamily_closedCoreAreaCovectors C hsphere hk hmin hβ hβ₁ hint (s+1) n hm
  let v₀ (b : E) := holderHeightSection C (V b)
  obtain ⟨O,hO,h₀,hDom,_,hEq⟩ := hAlign chart
  obtain ⟨P,hP,hP₀,hPDom,_,hEq'⟩ := hg.exists_open_height_eq_normalizedLinkChart chart
  have hagree : v₀ =ᶠ[𝓝 0] v := by
    filter_upwards [hO.mem_nhds h₀,hP.mem_nhds hP₀] with b hb hb'
    exact (hEq ⟨b,hDom hb⟩ hb).symm.trans (hEq' ⟨b,hPDom hb'⟩ hb')
  obtain ⟨t,ht,he⟩ := exists_ball_angularFluxAreaCovector_eq_of_eventuallyEq (A := A) (n := n) hagree hk
  have hv : v 0 = 0 := hagree.self_of_nhds.symm.trans hv₀
  have sub : ball (0 : J) (min r t) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have sub' : ball (0 : J) (min r t) ⊆ ball 0 t := ball_subset_ball (min_le_right _ _)
  obtain ⟨H⟩ := exists_simonAngularFluxEstimate_of_areaLift D hsphere v hv hk (s+1) hm ξ (lt_min hr ht) F
    (fun i => (hF i).mono sub) (fun i j hj x hx w => (hEval i j (sub hj) x hx w).trans
      (DFunLike.congr_fun (he (D.index i) x j (sub' hj)).2.1 w))
  exact ⟨D,⟨H⟩⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 256 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 4 in
set_option cleanup.letToHave false in
/-- The angular flux estimate holds for the gauge family used to construct
the physical Simon slice. -/
theorem HasSimonGaugeModelGeometry.exists_physicalAngularFluxBound
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (chart : NormalizedLinkChart A k)
    (hk : k=l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (s : ℕ) (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ D : AnnularChartCover A, HasPhysicalAngularFluxBound D hsphere v hk n s hm := by
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨D,⟨H⟩⟩ := hg.exists_angularFluxEstimate chart hk hmin hint s hm ξ
  exact ⟨D,hasPhysicalAngularFluxBound_of_chartEstimate D hsphere v hk s n hm e ξ hξ H⟩

end

end Schauder.Analyticity
