import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceBounds
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedJet
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedNorms

/-! # First axial differences of the three physical sources -/

namespace Schauder.Analyticity

open Metric Module Set TauCeti
open scoped ENNReal NNReal
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000
set_option cleanup.letToHave false

variable {l d k n s m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local instance stationarySourceArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationarySourceArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- The same jet function represents the physical sources on every cylinder. For every
signed step that fits, its full differenced source has small coefficient times the
difference of the eight weighted solution arguments on that cylinder. -/
theorem HasSimonGaugeModelGeometry.exists_physicalSource_tangentialDiffQuot [CompactSpace Γ]
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ)/2+2 < ((m+3:ℕ):ℝ)) :
    ∃ (F : SimonMixedArguments A k n (m+3) → SimonMixedSourceRange A k (m+3))
      (δ : ℝ≥0) (K : ℝ), 0 < δ ∧ 0 < K ∧
      (∀ (α : ℝ≥0) (_hα : 0 < α) {S : ℝ} (T : SimonWeakTranslationTrial A k n (m+3) S),
        T.mixedSeminorm α < (δ:ℝ≥0∞) →
        (∀ p ∈ cylinder n S, T.IsPhysicalMixedSource hs D v hk hl hc hm p (F (T.mixedArguments p))) ∧
        cylMinimalYOn A k α 1 (cylinder n S)
          (fun p => (F (T.mixedArguments p)).1.val) (fun p => (F (T.mixedArguments p)).2.1)
          (fun p => (F (T.mixedArguments p)).2.2) ≤
          ENNReal.ofReal (K*(T.mixedSeminorm α).toReal^2) ∧
        ∀ (t : ℝ) (e : Vec n) {R : ℝ}, ‖t • e‖ + R ≤ S →
          let f := F ∘ T.mixedArguments
          cylMinimalYOn A k α 1 (cylinder n R)
            (tangentialDiffQuot t e (fun p => (f p).1.val))
            (tangentialDiffQuot t e (fun p => (f p).2.1))
            (tangentialDiffQuot t e (fun p => (f p).2.2)) ≤
            ENNReal.ofReal (K*(T.mixedSeminorm α).toReal*
              (cylHolder α R (tangentialDiffQuot t e T.mixedArguments)).toReal)) ∧
      AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 := by
  obtain ⟨F,ε,hε,ha,hz,hd,hphys⟩ := hg.exists_analyticMixedJetSource hU h₀ hv chart D hk hl hc hint hm
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  obtain ⟨r,C,L,hr,hC,_,hN⟩ := exists_uniform_holderSubstitution ha hz hd
  let τ : ℝ≥0 := ⟨r/2,(half_pos hr).le⟩
  refine ⟨F,min ε τ,24*C,lt_min hε (half_pos hr),by positivity,?_,ha,hz,hd⟩
  intro α hα S T hT
  have hTε : T.mixedSeminorm α < (ε:ℝ≥0∞) := hT.trans_le (ENNReal.coe_le_coe.mpr (min_le_left _ _))
  have hTτ : T.mixedSeminorm α < (τ:ℝ≥0∞) := hT.trans_le (ENNReal.coe_le_coe.mpr (min_le_right _ _))
  let B := (T.mixedSeminorm α).toNNReal
  have hfin := hT.trans ENNReal.coe_lt_top
  have hB : 2*(B:ℝ) < r := by
    have h := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.coe_ne_top).2 hTτ
    change (T.mixedSeminorm α).toReal < r/2 at h
    change 2*(T.mixedSeminorm α).toReal < r
    linarith only [h]
  have hu := (T.cylHolder_mixedArguments_le α).trans_eq (ENNReal.coe_toNNReal hfin.ne).symm
  refine ⟨hphys α T hTε,?_,?_⟩
  · obtain ⟨Q,hQa,hQz,hQeval,_,hQd⟩ := hN α (JointCylinder n S)
    obtain ⟨y,he,hy⟩ := exists_holder_comp_of_flat_linearization (f := F) hα Q hC.le hQa
      hQz hQeval hQd (B := B) hB hu
    apply (cylMinimalYOn_le_of_jointCylinderSource y _ _ _ ?_).trans
    · exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hy (by norm_num : 0 ≤ (6:ℝ))).trans_eq
        (by change 6*(4*C*(B:ℝ)^2) = 24*C*(B:ℝ)^2; ring))
    · intro p
      rw [he]
  intro t e R hfit f
  obtain ⟨Q,hQa,_,hQeval,_,hQd⟩ := hN α (JointCylinder n R)
  obtain ⟨y,he,hy⟩ := exists_holder_tangentialDiffQuot_comp (f := F) hα Q hC.le hQa hQeval hQd
    (B := B) hB hu t e hfit
  apply (cylMinimalYOn_le_of_jointCylinderSource y _ _ _ ?_).trans
  · exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hy (by norm_num : 0 ≤ (6:ℝ))).trans_eq
      (by change 6*(4*C*(T.mixedSeminorm α).toReal*_) = _; ring))
  · intro p
    rw [he]
    rfl

end
end Schauder.Analyticity
