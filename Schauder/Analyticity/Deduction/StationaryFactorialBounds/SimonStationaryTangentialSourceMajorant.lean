import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceCoefficients
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedNorms
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHolderBounds

/-! # The coordinate-word coefficient estimate in the manuscript's source norm -/

namespace Schauder.Analyticity
open Metric TauCeti
open scoped ContDiff NNReal ENNReal BigOperators
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
local instance stationarySourceMajorantArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationarySourceMajorantArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

private theorem scale_factorial_sum (C L : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    6*((m.factorial:ℝ)*∑ ν ∈ Finset.range (m-1),
      (C*L^(ν+2))*orderedCompositionSum a (ν+2) m) =
      (m.factorial:ℝ)*∑ ν ∈ Finset.range (m-1),
        ((6*C)*L^(ν+2))*orderedCompositionSum a (ν+2) m := by
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- The mixed Y norm of the full spatial source derivative satisfies the
factorial ordered-composition recurrence. Only the lower-order coordinate
bounds enter the nonlinear remainder. -/
theorem exists_mixedSource_coordinateDeriv_majorant (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : fderiv ℝ F 0 = 0) :
    ∃ (δ : ℝ≥0) (K C L : ℝ), 0 < δ ∧ 0 < K ∧ 0 < C ∧ 0 < L ∧
      ∀ (α : ℝ≥0) (_ : 0 < α) {S : ℝ} (T : SimonWeakTranslationTrial A k n s S)
        (_ : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n S)),
        T.mixedSeminorm α < (δ:ℝ≥0∞) →
        ∀ (m : ℕ) (_ : 0 < m) (a : ℕ → ℝ) (_ : ∀ o, 0 ≤ a o),
        (∀ o < m, 0 < o → ∀ k : Fin o → Fin n,
          cylHolder α S (cylinderTangentialCoordinateDeriv o k T.mixedArguments) ≤
            ENNReal.ofReal ((o.factorial:ℝ)*a o)) →
        ∀ j : Fin m → Fin n, cylHolder α S (cylinderTangentialCoordinateDeriv m j T.mixedArguments) < ⊤ →
        let f := cylinderTangentialCoordinateDeriv m j (F ∘ T.mixedArguments)
        cylMinimalYOn A k α 1 (cylinder n S) (fun p => (f p).1.val)
          (fun p => (f p).2.1) (fun p => (f p).2.2) ≤
          ENNReal.ofReal (K*(T.mixedSeminorm α).toReal*
            (cylHolder α S (cylinderTangentialCoordinateDeriv m j T.mixedArguments)).toReal +
            (m.factorial:ℝ)*∑ ν ∈ Finset.range (m-1),
              (C*L^(ν+2))*orderedCompositionSum a (ν+2) m) := by
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  obtain ⟨r,C,L,hr,hC,hL,hN⟩ := exists_uniform_holderSubstitution ha hz hd
  let δ : ℝ≥0 := ⟨r/2,(half_pos hr).le⟩
  refine ⟨δ,24*C,6*C,2*L,half_pos hr,by positivity,by positivity,by positivity,?_⟩
  intro α hα S T hT hsmall m hm a ha₀ hlow j htop f
  have hfin := hsmall.trans ENNReal.coe_lt_top
  let b := (T.mixedSeminorm α).toNNReal
  have hb : 2*(b:ℝ) < r := by
    have h := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.coe_ne_top).2 hsmall
    change (T.mixedSeminorm α).toReal < r/2 at h
    change 2*(T.mixedSeminorm α).toReal < r
    linarith only [h]
  have hu := (T.cylHolder_mixedArguments_le α).trans_eq (ENNReal.coe_toNNReal hfin.ne).symm
  obtain ⟨Q,hQa,_,he,hQB,hQd⟩ := hN α (JointCylinder n S)
  obtain ⟨Y,hY,hbY⟩ := exists_holder_coordinateDeriv_comp_le_orderedCompositionSum hα hm j hT
    hC.le hL.le hQa he hQB hQd b hu hb a ha₀ hlow htop
  apply (cylMinimalYOn_le_of_jointCylinderSource Y _ _ _ ?_).trans
  · apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left hbY (by norm_num : 0 ≤ (6:ℝ))).trans_eq
    rw [mul_add,scale_factorial_sum]
    congr 1
    change 6*(4*C*(b:ℝ)*_) = 24*C*(b:ℝ)*_
    ring
  · intro p
    rw [hY]
end
end Schauder.Analyticity
