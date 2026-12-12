import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxGauge

/-! # Sobolev area covectors for the prescribed Simon gauge family -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace NNReal Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set ↥(linkDegreeOneSubspace A k)}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1100
set_option maxHeartbeats 5500000

/-- A common Sobolev lift of the physical gauge family's area covectors on the
closed cores of a finite cover, with a radius independent of the chart index. -/
theorem HasSimonGaugeModelGeometry.exists_translationSourceAreaLift
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (m : ℕ) (hm : Module.finrank ℝ (Vec l) < 2 * (m : ℝ)) :
    ∃ (D : AnnularChartCover A) (r : ℝ) (F : Fin D.count → 𝒥 → H^{(m : ℝ)}(Vec l)),
      0 < r ∧ (∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r)) ∧
      ∀ i (z : 𝒥), z ∈ ball (0 : 𝒥) r → ∀ x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a : 𝒥,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a := by
  let E := ↥(linkDegreeOneSubspace A k)
  let J := SimonAreaFirstJet E n d l
  let C := annularChartCover A
  let β : ℝ≥0 := 1/2
  have hβ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  obtain ⟨V,ρ,D,r,F,hρ,hv₀,_,hAlign,hr,hF,hEval⟩ :=
    exists_normalizedFamily_closedCoreAreaCovectors C hs hk hmin hβ hβ₁ hint m n hm
  let v₀ (b : E) := holderHeightSection C (V b)
  obtain ⟨O,hO,h₀,hDom,_,hEq⟩ := hAlign chart
  obtain ⟨P,hP,hP₀,hPDom,_,hEq'⟩ := hg.exists_open_height_eq_normalizedLinkChart chart
  have hagree : v₀ =ᶠ[𝓝 0] v := by
    filter_upwards [hO.mem_nhds h₀,hP.mem_nhds hP₀] with b hb hb'
    exact (hEq ⟨b,hDom hb⟩ hb).symm.trans (hEq' ⟨b,hPDom hb'⟩ hb')
  obtain ⟨t,ht,he⟩ := exists_ball_angularFluxAreaCovector_eq_of_eventuallyEq (A := A) (n := n) hagree hk
  have sub : ball (0 : J) (min r t) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have sub' : ball (0 : J) (min r t) ⊆ ball 0 t := ball_subset_ball (min_le_right _ _)
  refine ⟨D,min r t,F,lt_min hr ht,fun i => (hF i).mono sub,?_⟩
  intro i z hz x hx a
  exact (hEval i z (sub hz) x hx a).trans (congrArg (fun L : J →L[ℝ] ℝ => L a) (he (D.index i) x z (sub' hz)).2.1)

end
end Schauder.Analyticity
