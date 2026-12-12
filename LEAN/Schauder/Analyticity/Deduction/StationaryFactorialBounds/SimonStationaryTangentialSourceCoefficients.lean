import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceEndpoints
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceEvaluation
import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceCoefficientBounds

/-! # Factorial coefficients of the source along actual coordinate words -/

namespace Schauder.Analyticity
open Metric Set TauCeti
open scoped ContDiff NNReal ENNReal BigOperators Topology
noncomputable section

open private partSize_lt_of_two_le from Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m n : ℕ} {α : ℝ≥0} {S : ℝ}

/-- Realize the old coordinate jets individually in Hölder space. The actual
differentiated source is the sum of one small top term and a factorial
ordered-composition bound, with no continuity assumption on Hölder translations. -/
theorem exists_holder_coordinateDeriv_comp_le_orderedCompositionSum (hα : 0 < α)
    (hm : 0 < m) (j : Fin m → Fin n) {u : Point n → E} (hu : ContDiffOn ℝ ∞ u (cylinder n S))
    {f : E → F} {Q : HolderSpace α (JointCylinder n S) E → HolderSpace α (JointCylinder n S) F}
    {C L r : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (ha : AnalyticOnNhd ℝ Q (ball 0 r)) (he : ∀ w ∈ ball 0 r, ∀ x, Q w x = f (w x))
    (hQB : ∀ w ∈ ball 0 r, ∀ o, ‖iteratedFDeriv ℝ o Q w‖ ≤ (o.factorial:ℝ)*(C*L^o))
    (hQd : ∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C*‖w‖)
    (b : ℝ≥0) (huB : cylHolder α S u ≤ b) (hb : 2*(b:ℝ) < r)
    (a : ℕ → ℝ) (hpos : ∀ o, 0 ≤ a o)
    (hLow : ∀ o < m, 0 < o → ∀ k : Fin o → Fin n,
      cylHolder α S (cylinderTangentialCoordinateDeriv o k u) ≤ ENNReal.ofReal ((o.factorial:ℝ)*a o))
    (htop : cylHolder α S (cylinderTangentialCoordinateDeriv m j u) < ⊤) :
    ∃ Y : HolderSpace α (JointCylinder n S) F,
      (∀ p : JointCylinder n S, Y p = cylinderTangentialCoordinateDeriv m j (f ∘ u) p.point) ∧
      ‖Y‖ ≤ 4*C*(b:ℝ)*(cylHolder α S (cylinderTangentialCoordinateDeriv m j u)).toReal +
        (m.factorial:ℝ)*∑ ν ∈ Finset.range (m-1),
          (C*(2*L)^(ν+2))*orderedCompositionSum a (ν+2) m := by
  classical
  have ho : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨w,hw,hwB⟩ := exists_jointCylinderHolder_of_bound hα u b huB
  have hwb := mem_ball_zero_iff.mpr (hwB.trans_lt hb)
  have hf : ContDiffOn ℝ ∞ (f ∘ u) (cylinder n S) := by
    intro p hp
    have h := analyticAt_value_of_holderSubstitution ha he hwb (JointCylinder.ofMem p hp)
    rw [hw] at h
    exact h.contDiffAt.comp_contDiffWithinAt p (hu p hp)
  let J (o : ℕ) (k : Fin o → Fin n) := cylinderTangentialCoordinateDeriv o k u
  let D := cylHolder α S (J m j)
  obtain ⟨x,hx,hxB⟩ := exists_jointCylinderHolder_of_bound hα (J m j) D.toNNReal
    (le_of_eq (ENNReal.coe_toNNReal htop.ne).symm)
  have blocks (c : OrderedFinpartition m) (hc : 2 ≤ c.length) (i : Fin c.length) :
      ∃ z : HolderSpace α (JointCylinder n S) E,
        (∀ p : JointCylinder n S, z p = J (c.partSize i) (j ∘ c.emb i) p.point) ∧
        ‖z‖ ≤ 2*((c.partSize i).factorial:ℝ)*a (c.partSize i) := by
    let o := c.partSize i
    let K : ℝ≥0 := ⟨(o.factorial:ℝ)*a o,mul_nonneg (Nat.cast_nonneg _) (hpos _)⟩
    have h := hLow o (partSize_lt_of_two_le c hc i) (c.partSize_pos i) (j ∘ c.emb i)
    obtain ⟨z,hz,hzB⟩ := exists_jointCylinderHolder_of_bound hα (J o (j ∘ c.emb i)) K
      (h.trans_eq (ENNReal.ofReal_eq_coe_nnreal K.coe_nonneg))
    exact ⟨z,hz,hzB.trans_eq (mul_assoc _ _ _).symm⟩
  let z (c : OrderedFinpartition m) (i : Fin c.length) :=
    if hc : 2 ≤ c.length then (blocks c hc i).choose else 0
  have hZ (c : OrderedFinpartition m) (hc : 2 ≤ c.length) (i : Fin c.length) :
      (∀ p : JointCylinder n S, z c i p = J (c.partSize i) (j ∘ c.emb i) p.point) ∧
      ‖z c i‖ ≤ 2*((c.partSize i).factorial:ℝ)*a (c.partSize i) := by
    simpa only [z,dite_eq_left hc] using (blocks c hc i).choose_spec
  refine ⟨stationarySourceChainJet Q w x z,?_,?_⟩
  · intro p
    rw [cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hf m j p.property]
    apply stationarySourceChainJet_apply_eq_iteratedFDeriv ha he hwb hm x z p
      ((hu.contDiffAt (ho.mem_nhds p.property)).of_le (by simp)) (fun i => tangentDir (j i)) (hw p)
    · exact (hx p).trans (cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hu m j p.property)
    · exact fun c hc i => ((hZ c hc i).1 p).trans
        (cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hu _ _ p.property)
  · apply (norm_stationarySourceChainJet_le_orderedCompositionSum z a hC hL
      (hQB _ hwb) (fun c hc i => (hZ c hc i).2)).trans
    apply add_le_add _ le_rfl
    exact (mul_le_mul ((hQd w hwb).trans (mul_le_mul_of_nonneg_left hwB hC)) hxB
      (norm_nonneg _) (mul_nonneg hC (by positivity))).trans_eq (by change C*(2*(b:ℝ))*(2*D.toReal) = _; ring)

end
end Schauder.Analyticity
