import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonStationaryTangentialSystem
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSource
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical

/-! # The stationary unit system and the signed differences of its common source -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local instance stationaryUnitSystemMixedArgumentsNormedAddCommGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryUnitSystemMixedArgumentsNormedSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- The physical unit trial solves the exact linear system with the common
analytic jet function as forcing. Its full source norm is quadratic and
its signed axial differences have a coefficient proportional to the small
mixed solution norm. The same function and constants work for all slices. -/
theorem HasSimonGaugeModelGeometry.exists_unitStationaryMixedSystem
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ)/2+2 < ((s+3:ℕ):ℝ)) :
    ∃ (F : SimonMixedArguments A k n (s+3) → SimonMixedSourceRange A k (s+3))
      (δ : ℝ≥0) (K : ℝ), 0 < δ ∧ 0 < K ∧
      AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A k)}
        {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice D J L →
        IsMultiplicityOneStationary (k+n) M → 0 < τ →
        (∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) →
        ∀ {α : ℝ≥0} (_ : 0 < α) {B : ℝ},
        P.HasUnitMixedControl (s+3) (by omega) α B → ENNReal.ofReal B < (δ : ℝ≥0∞) →
        ∃ T : SimonWeakTranslationTrial A k n (s+3) 1,
          T.HasCanonicalAngular ∧ T.center = P.unitCenter ∧ T.label = P.unitLabel ∧
          T.height = (fun p => (τ/16)⁻¹ • P.sobolevHeight (s+3) (spineRescale 0 (τ/16) p)) ∧
          EqOn (T.physicalHeight hs hm)
            (fun p => (τ/16)⁻¹ • P.height (spineRescale 0 (τ/16) p)) (cylinder n 1) ∧
          T.mixedSeminorm α + (cylSup 1 T.height + cylSup 1 T.center +
            cylSup 1 (fun p => p.1 • T.label p)) ≤ ENNReal.ofReal B ∧
          let f := F ∘ T.mixedArguments
          (∀ p ∈ cylinder n 1, T.IsPhysicalMixedSource hs D v hk hl hc hm p (f p)) ∧
          MinimalLinearSystemOn A k 1 T.height (fun p => (f p).1.val)
            T.center (fun p => (f p).2.1) T.label (fun p => (f p).2.2) ∧
          cylMinimalYOn A k α 1 (cylinder n 1) (fun p => (f p).1.val)
            (fun p => (f p).2.1) (fun p => (f p).2.2) ≤ ENNReal.ofReal (K*(T.mixedSeminorm α).toReal^2) ∧
          ∀ (t : ℝ) (e : Vec n) {r : ℝ}, ‖t • e‖ + r ≤ 1 →
            cylMinimalYOn A k α 1 (cylinder n r)
              (tangentialDiffQuot t e (fun p => (f p).1.val))
              (tangentialDiffQuot t e (fun p => (f p).2.1))
              (tangentialDiffQuot t e (fun p => (f p).2.2)) ≤
            ENNReal.ofReal (K*(T.mixedSeminorm α).toReal*
              (cylHolder α r (tangentialDiffQuot t e T.mixedArguments)).toReal) := by
  obtain ⟨F,δ,K,hδ,hK,hF,hA,hZ,hD⟩ :=
    hg.exists_physicalSource_tangentialDiffQuot hU h₀ hv chart D hk hl hc hint hm
  refine ⟨F,δ,K,hδ,hK,hA,hZ,hD,?_⟩
  intro M Φ b bounds σ τ ε R C Cs q P J L E hM hτ hb α hα B hControl hSmall
  obtain ⟨T₀,ha,hbT,hHeight,hPhys,hBound₀⟩ := P.exists_unitWeakMixedTrial hτ (by omega) hm hControl
  let T := T₀.canonicalAngular
  have hBound : T.mixedSeminorm α + (cylSup 1 T.height + cylSup 1 T.center +
      cylSup 1 (fun p => p.1 • T.label p)) ≤ ENNReal.ofReal B :=
    (add_le_add (T₀.mixedSeminorm_canonicalAngular_le α) le_rfl).trans hBound₀
  have hX : T.mixedSeminorm α ≤ ENNReal.ofReal B := le_self_add.trans hBound
  have hAnchor := (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp
    (ENNReal.add_lt_top.mp (hBound.trans_lt ENNReal.ofReal_lt_top)).2).1).2
  obtain ⟨hSource,hY,hDiff⟩ := hF α hα T (hX.trans_lt hSmall)
  refine ⟨T,T₀.hasCanonicalAngular_canonicalAngular,ha,hbT,hHeight,hPhys,hBound,hSource,?_,hY,hDiff⟩
  exact E.unitMinimalLinearSystem_of_physicalMixedSource hg hU hk hl hc hM hτ hb (by omega) hm
    T ha hbT hPhys (hX.trans_lt ENNReal.ofReal_lt_top) hAnchor (F ∘ T.mixedArguments)
    hSource (hY.trans_lt ENNReal.ofReal_lt_top)

end
end Schauder.Analyticity
