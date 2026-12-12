import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Analytic uniform jets on the fixed link chart cover -/

namespace Schauder.Analyticity

open Set TauCeti
open scoped NNReal BoundedContinuousFunction

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2500000 in
/-- Analytic dependence in a higher Hölder height space gives analytic
dependence of every requested lower jet on a subset of a fixed chart. -/
theorem exists_analytic_heightJets_on_fixed_chart
    (C : AnnularChartCover A) (hα : α ≤ 1) {U : Set E}
    (V : E → linkNormalHolderHeightSpace C α) {n m : ℕ} (hm : m ≤ 2 + n)
    (V' : E → linkNormalChartHolderSpace C (2 + n) α) (hV' : AnalyticOnNhd ℝ V' U)
    (hLower : ∀ b ∈ U, linkHigherHolderHeightInclusionL C hα n (V' b) = V b)
    (j : Fin C.count) {K : Set (Vec l)} (hK : K ⊆ (C.heightChartOpens j : Set (Vec l))) :
    ∃ F : E → K →ᵇ (ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d)),
      AnalyticOnNhd ℝ F U ∧ ∀ b ∈ U, ∀ p : K, F b p =
        iteratedFDeriv ℝ m (fun q => (holderHeightSection C (V b) (A.param (C.index j) q)).val) p := by
  let i : Fin ((2 + n) + 1) := ⟨m, by omega⟩
  let inclusion : C(K, C.heightChartOpens j) :=
    ⟨fun p => ⟨p.val, hK p.property⟩, continuous_subtype_val.subtype_mk _⟩
  let chart : linkNormalChartHolderSpace C (2 + n) α →L[ℝ]
      CkHolderSpaceOn (2 + n) α (C.heightChartOpens j) (Vec d) :=
    (ContinuousLinearMap.proj (φ := fun k : Fin C.count =>
      CkHolderSpaceOn (2 + n) α (C.heightChartOpens k) (Vec d)) j).comp
      (linkNormalChartHolderSpace C (2 + n) α).subtypeL
  let jet : CkHolderSpaceOn (2 + n) α (C.heightChartOpens j) (Vec d) →L[ℝ]
      (C.heightChartOpens j →ᵇ (ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d))) :=
    CkHolderSpaceOn.iteratedFDerivL i
  let restrict := BoundedContinuousFunction.compContinuousCLM
    (ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d)) ℝ inclusion
  let S := linkNormalChartHolderSpace C (2 + n) α
  let Y := CkHolderSpaceOn (2 + n) α (C.heightChartOpens j) (Vec d)
  let Z := C.heightChartOpens j →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d)
  let T := K →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d)
  let getChart (b : E) : Y := chart (V' b)
  let getJet (b : E) : Z := jet (getChart b)
  let F (b : E) : T := restrict (getJet b)
  have hF : AnalyticOnNhd ℝ F U := by
    intro b hb
    have hc₀ : AnalyticAt ℝ (⇑chart) (V' b) :=
      @ContinuousLinearMap.analyticAt ℝ _ ↥S _ _ Y _ _ chart (V' b)
    have hc : AnalyticAt ℝ getChart b := hc₀.comp (f := V') (x := b) (hV' b hb)
    have hj₀ : AnalyticAt ℝ (⇑jet) (getChart b) :=
      @ContinuousLinearMap.analyticAt ℝ _ Y _ _ Z _ _ jet (getChart b)
    have hj : AnalyticAt ℝ getJet b := hj₀.comp (f := getChart) (x := b) hc
    have hr : AnalyticAt ℝ (⇑restrict) (getJet b) :=
      @ContinuousLinearMap.analyticAt ℝ _ Z _ _ T _ _ restrict (getJet b)
    exact hr.comp (f := getJet) (x := b) hj
  refine ⟨F, hF, ?_⟩
  intro b hb p
  have he (q : C.heightChartOpens j) :
      (holderHeightSection C (V b) (A.param (C.index j) q)).val = (V' b).val j q := by
    have hmap := congrArg
      (fun W : linkNormalHolderHeightSpace C α =>
        (holderHeightSection C W (A.param (C.index j) q)).val) (hLower b hb).symm
    exact hmap.trans (holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα n (V' b) j q)
  let g (q : Vec l) := (holderHeightSection C (V b) (A.param (C.index j) q)).val
  have hj := ((V' b).val j).iteratedFDeriv_eq (g := g) he i (inclusion p)
  change ((V' b).val j).iteratedFDeriv i (inclusion p) = iteratedFDeriv ℝ m g p.val
  exact hj.symm

end Schauder.Analyticity
