import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedJet
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHolderBounds
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedRestriction
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSpace

/-! # The joint analytic source on the weak mixed solution space -/

namespace Schauder.Analyticity

open Metric Module Set TauCeti
open scoped ENNReal NNReal
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 6000000
set_option cleanup.letToHave false

/-- A flat real-analytic map with a factorial bound at every order, a small
linearization and a specified identification of its values. -/
structure IsAnalyticMixedMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E → F) (r C L : ℝ) (identification : Prop) : Prop where
  analytic : AnalyticOnNhd ℝ Q (ball 0 r)
  map_zero : Q 0 = 0
  derivative_zero : fderiv ℝ Q 0 = 0
  factorial_bound : ∀ w ∈ ball 0 r, ∀ j : ℕ, ‖iteratedFDeriv ℝ j Q w‖ ≤ (j.factorial:ℝ)*(C*L^j)
  linear_bound : ∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C*‖w‖
  identifies : identification

private theorem exists_uniform_subspaceSubstitution {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∀ (α : ℝ≥0) (X : Type) [MetricSpace X] (S : Submodule ℝ (HolderSpace α X E)),
        ∃ Q : S → HolderSpace α X F,
          IsAnalyticMixedMap Q r C L (∀ w ∈ ball 0 r, ∀ x, Q w x = f (w.val x)) := by
  obtain ⟨r,C,L,hr,hC,hL,hN⟩ := exists_uniform_holderSubstitution ha hz hd
  refine ⟨r,C,L,hr,hC,hL,?_⟩
  intro α X _ S
  obtain ⟨N,haN,hN₀,heval,hjN,hdN⟩ := hN α X
  obtain ⟨hqa,hqj,hqd⟩ := analyticOnNhd_submodule_restriction S haN hjN hdN
  have hflat : fderiv ℝ (N ∘ S.subtypeL) 0 = 0 :=
    norm_le_zero_iff.mp (by simpa only [norm_zero,mul_zero] using hqd 0 (mem_ball_self hr))
  refine ⟨N ∘ S.subtypeL,hqa,hN₀,hflat,hqj,hqd,?_⟩
  intro w hw x
  exact heval w.val (mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp hw)) x

variable {l d k n s t : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The normed mixed trial in the cylinder Hölder coordinates. -/
def SimonWeakTranslationTrial.mixedSolution {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {α : ℝ≥0} (hα : 0 < α) (hT : T.mixedSeminorm α < ⊤) :
    simonMixedSolutionSpace A hs k n s α R :=
  ⟨T.holderArguments hα hT,T.holderArguments_mem hs hα hT⟩

private theorem mixedSolution_mem_ball {R r : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {α : ℝ≥0} (hα : 0 < α) (hf : T.mixedSeminorm α < ⊤)
    (h : (T.mixedSeminorm α).toReal < r/2) : T.mixedSolution hs hα hf ∈ ball 0 r :=
  mem_ball_zero_iff.mpr ((T.holderArguments_spec hα hf).2.trans_lt (by linarith only [h]))

/-- Cylinder Hölder fields in the geometric high, translation and degree-one range. -/
abbrev SimonMixedSourceSpace (A : LinkAtlas l Γ) (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :=
  HolderSpace α (JointCylinder n R) (SimonMixedSourceRange A k s)

variable [CompactSpace Γ]

/-- One pointwise jet function determines the source maps on every cylinder. This lets
restrictions and translations evaluate the same function at matching weighted jets. -/
theorem HasSimonGaugeModelGeometry.exists_analyticMixedSourceWithJet
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((t+3:ℕ):ℝ)) :
    ∃ (F : SimonMixedArguments A k n (t+3) → SimonMixedSourceRange A k (t+3)) (ε : ℝ≥0)
      (r C L : ℝ), 0 < ε ∧ 0 < r ∧ 0 < C ∧ 0 < L ∧
      (∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n (t+3) R),
        T.mixedSeminorm α < (ε:ℝ≥0∞) → ∀ p ∈ cylinder n R,
        T.IsPhysicalMixedSource hs D v hk hl hc ht p (F (T.mixedArguments p))) ∧
      ∀ (α : ℝ≥0) (R : ℝ),
      ∃ Q : simonMixedSolutionSpace A hs k n (t+3) α R → SimonMixedSourceSpace A k n (t+3) α R,
        IsAnalyticMixedMap Q r C L (∀ w ∈ ball 0 r, ∀ p, Q w p = F (w.val p)) := by
  let jet := hg.exists_analyticMixedJetSource hU h₀ hv chart D hk hl hc hint ht
  let F := jet.choose
  let ε := jet.choose_spec.choose
  have hj := jet.choose_spec.choose_spec
  let _ : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  have lift := exists_uniform_subspaceSubstitution (f := F) hj.2.1 hj.2.2.1 hj.2.2.2.1
  let r := lift.choose
  let C := lift.choose_spec.choose
  let L := lift.choose_spec.choose_spec.choose
  have hN := lift.choose_spec.choose_spec.choose_spec
  exact ⟨F,ε,r,C,L,hj.1,hN.1,hN.2.1,hN.2.2.1,hj.2.2.2.2,fun α R =>
    hN.2.2.2 α (JointCylinder n R) (simonMixedSolutionSpace A hs k n (t+3) α R)⟩

/-- Analyticity, the all-orders differentiated bound and the small linearization estimate
for the same joint map that realizes the three physical sources of every small weak trial.
The constants precede the cylinder radius and Hölder exponent. -/
theorem HasSimonGaugeModelGeometry.exists_analyticMixedSource
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((t+3:ℕ):ℝ)) :
    ∃ (δ : ℝ≥0) (r C L : ℝ), 0 < δ ∧ 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∀ (α : ℝ≥0) (hα : 0 < α) (R : ℝ),
      ∃ Q : simonMixedSolutionSpace A hs k n (t+3) α R → SimonMixedSourceSpace A k n (t+3) α R,
        IsAnalyticMixedMap Q r C L (∀ (T : SimonWeakTranslationTrial A k n (t+3) R) (hT : T.mixedSeminorm α < (δ:ℝ≥0∞)),
          let w := T.mixedSolution hs hα (hT.trans ENNReal.coe_lt_top)
          w ∈ ball 0 r ∧ ∀ p : JointCylinder n R,
            T.IsPhysicalMixedSource hs D v hk hl hc ht p.point (Q w p)) := by
  let model := hg.exists_analyticMixedSourceWithJet hU h₀ hv chart D hk hl hc hint ht
  let F := model.choose
  let data := model.choose_spec
  let ε := data.choose
  let scale := data.choose_spec
  let r := scale.choose
  let coeff := scale.choose_spec
  let C := coeff.choose
  let growth := coeff.choose_spec
  let L := growth.choose
  have cert := growth.choose_spec
  have hr : 0 < r := cert.2.1
  let τ : ℝ≥0 := ⟨r/2, (half_pos hr).le⟩
  refine ⟨min ε τ,r,C,L,lt_min cert.1 (half_pos hr),hr,cert.2.2.1,cert.2.2.2.1,?_⟩
  intro α hα R
  let family := cert.2.2.2.2.2 α R
  let Q := family.choose
  have hq := family.choose_spec
  refine ⟨Q,hq.analytic,hq.map_zero,hq.derivative_zero,hq.factorial_bound,hq.linear_bound,?_⟩
  intro T hT w
  have hf := hT.trans ENNReal.coe_lt_top
  have hreal : (T.mixedSeminorm α).toReal < r/2 := by
    have h : T.mixedSeminorm α < (τ:ℝ≥0∞) := hT.trans_le (ENNReal.coe_le_coe.mpr (min_le_right ε τ))
    exact (ENNReal.toReal_lt_toReal hf.ne ENNReal.coe_ne_top).2 h
  have hw : w ∈ ball 0 r := mixedSolution_mem_ball T hs hα hf hreal
  refine ⟨hw,fun p => ?_⟩
  have he : T.mixedSeminorm α < (ε:ℝ≥0∞) := hT.trans_le (ENNReal.coe_le_coe.mpr (min_le_left ε τ))
  have hwpt : w.val p = T.mixedArguments p.point := (T.holderArguments_spec hα hf).1 p
  have hvalue := (hq.identifies w hw p).trans (congrArg F hwpt)
  exact (congrArg (T.IsPhysicalMixedSource hs D v hk hl hc ht p.point) hvalue).mpr
    (cert.2.2.2.2.1 α T he p.point p.property)

end
end Schauder.Analyticity
