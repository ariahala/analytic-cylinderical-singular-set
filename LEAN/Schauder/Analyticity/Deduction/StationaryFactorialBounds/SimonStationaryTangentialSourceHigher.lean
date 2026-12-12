import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceEndpoints
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceEvaluation
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceRemainder
import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

/-! # The higher finite-difference estimate for the full differentiated source -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped BigOperators NNReal ENNReal Topology ContDiff

noncomputable section

open private partSize_lt_of_two_le from Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {n m : ℕ} {R S : ℝ} {α : ℝ≥0}

/-- On any inner cylinder admitting the signed shift, estimate the difference of
the full m-th source derivative. All proper subjets use only the old bound P
through order m. The constant multiplying the new top-field difference is 8 C b,
independent of m and of the lower-jet bounds. -/
theorem cylHolder_tangentialDiffQuot_coordinateDeriv_comp_le (hα : 0 < α) (hm : 0 < m)
    (j : Fin m → Fin n) (i : Fin n) (u : Point n → E) (f : E → F)
    (hu : ContDiffOn ℝ ∞ u (cylinder n S)) (b P : ℝ≥0)
    (huB : cylHolder α S u ≤ b)
    (hP : ∀ o ≤ m, ∀ k : Fin o → Fin n, cylHolder α S (cylinderTangentialCoordinateDeriv o k u) ≤ P)
    {r C : ℝ} (hC : 0 ≤ C) (hb : 2*(b:ℝ) < r) (B : ℕ → ℝ)
    (hN : ∀ s : ℝ, ∃ Q : HolderSpace α (JointCylinder n s) E → HolderSpace α (JointCylinder n s) F,
      AnalyticOnNhd ℝ Q (ball 0 r) ∧ (∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p)) ∧
      (∀ w ∈ ball 0 r, ∀ o, ‖iteratedFDeriv ℝ o Q w‖ ≤ B o) ∧
      (∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C*‖w‖))
    {t : ℝ} (ht : t ≠ 0) (hfit : ‖t • EuclideanSpace.single i (1:ℝ)‖ + R ≤ S) :
    cylHolder α R (tangentialDiffQuot t (EuclideanSpace.single i (1:ℝ))
      (cylinderTangentialCoordinateDeriv m j (f ∘ u))) ≤ ENNReal.ofReal
      (8*C*(b:ℝ)*(cylHolder α R (tangentialDiffQuot t (EuclideanSpace.single i (1:ℝ))
        (cylinderTangentialCoordinateDeriv m j u))).toReal +
        2*stationarySourceJetRemainder m B (4*(P:ℝ))) := by
  classical
  let e : Vec n := EuclideanSpace.single i (1:ℝ)
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  let T := spineRescale (t • e) 1
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • e))).trans hfit
  have hsub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (ball_subset_ball hRS)
  have hmap : MapsTo T (cylinder n R) (cylinder n S) :=
    mapsTo_spineRescale_cylinder _ zero_lt_one (by simpa only [one_mul] using hfit)
  have hcomp : ContDiffOn ℝ ∞ (f ∘ u) (cylinder n S) := by
    obtain ⟨Q,ha,he,_,_⟩ := hN S
    obtain ⟨w,hw,hwB⟩ := exists_jointCylinderHolder_of_bound hα u b huB
    intro p hp
    have hf := analyticAt_value_of_holderSubstitution ha he (mem_ball_zero_iff.mpr (hwB.trans_lt hb))
      (JointCylinder.ofMem p hp)
    rw [hw] at hf
    exact hf.contDiffAt.comp_contDiffWithinAt p (hu p hp)
  let H := HolderSpace α (JointCylinder n R) E
  obtain ⟨Q,hQa,hQe,hQB,hQd⟩ := hN R
  obtain ⟨w,w',hw,hw',hwB,hwB',hwd⟩ := exists_tangentialHolderEndpoints hα t e hfit u b huB
  have hwball := mem_ball_zero_iff.mpr (hwB.trans_lt hb)
  have hwball' := mem_ball_zero_iff.mpr (hwB'.trans_lt hb)
  let J (o : ℕ) (k : Fin o → Fin n) := cylinderTangentialCoordinateDeriv o k u
  have reps (o : ℕ) (k : Fin o → Fin n) (ho : o ≤ m) :=
    exists_tangentialHolderEndpoints hα t e hfit (J o k) P (hP o ho k)
  obtain ⟨x,y,hx,hy,_,hyP,hxy⟩ := reps m j le_rfl
  have block (c : OrderedFinpartition m) (k : Fin c.length) :=
    reps (c.partSize k) (j ∘ c.emb k) (c.partSize_le k)
  choose z z' hz hz' hzP hzP' hzd using block
  have diff (o : ℕ) (k : Fin o → Fin n) (ho : o < m) :
      (cylHolder α R (tangentialDiffQuot t e (J o k))).toReal ≤ 2*(P:ℝ) := by
    have hj := hP (o+1) ho (Fin.cons i k)
    have h := cylHolder_tangentialDiffQuot_coordinateDeriv_le hu o k i ht hfit
      (hj.trans_lt ENNReal.coe_lt_top)
    have hh := h.trans (mul_le_mul_of_nonneg_left hj (by norm_num : 0 ≤ (2:ℝ≥0∞)))
    exact (ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) ENNReal.coe_lt_top).ne hh).trans_eq (by simp)
  have hbase : ‖t⁻¹ • (w-w')‖ ≤ 4*(P:ℝ) := by
    have hh := diff 0 (fun k => k.elim0) hm
    exact hwd.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring))
  have hP₄ : 2*(P:ℝ) ≤ 4*(P:ℝ) := by linarith only [P.coe_nonneg]
  have hblocks (c : OrderedFinpartition m) (hc : 2 ≤ c.length) :
      ‖z c‖ ≤ 4*(P:ℝ) ∧ ‖z' c‖ ≤ 4*(P:ℝ) ∧ ‖t⁻¹ • (z c-z' c)‖ ≤ 4*(P:ℝ) := by
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => (hzP c k).trans hP₄),
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => (hzP' c k).trans hP₄),
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => ?_)⟩
    exact (hzd c k).trans ((mul_le_mul_of_nonneg_left (diff _ _ (partSize_lt_of_two_le c hc k))
      (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring))
  let Y := t⁻¹ • (stationarySourceChainJet Q w x z - stationarySourceChainJet Q w' y z')
  have val (p : JointCylinder n R) : tangentialDiffQuot t e
      (cylinderTangentialCoordinateDeriv m j (f ∘ u)) p.point = Y p := by
    let dirs (a : Fin m) := tangentDir (j a)
    have atPoint (a : Point n) (ha : a ∈ cylinder n S) (w₀ top : H)
        (Z : (c : OrderedFinpartition m) → Fin c.length → H)
        (hw₀ : w₀ ∈ ball 0 r) (hwv : w₀ p = u a) (htop : top p = J m j a)
        (hzv : ∀ c k, Z c k p = J (c.partSize k) (j ∘ c.emb k) a) :
        stationarySourceChainJet Q w₀ top Z p = cylinderTangentialCoordinateDeriv m j (f ∘ u) a := by
      rw [cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hcomp m j ha]
      apply stationarySourceChainJet_apply_eq_iteratedFDeriv hQa hQe hw₀ hm top Z p
        (((hu.contDiffAt (hOpen.mem_nhds ha)).of_le (by simp))) dirs hwv
      · exact htop.trans (cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hu m j ha)
      · exact fun c _ k => (hzv c k).trans (cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hu _ _ ha)
    change _ = (t⁻¹ • (stationarySourceChainJet Q w x z - stationarySourceChainJet Q w' y z')) p
    rw [HolderSpace.smul_apply,HolderSpace.sub_apply,
      atPoint (T p.point) (hmap p.property) w x z hwball (hw p) (hx p) (fun c k => hz c k p),
      atPoint p.point (hsub p.property) w' y z' hwball' (hw' p) (hy p) (fun c k => hz' c k p)]
    rfl
  have hY := norm_smul_sub_stationarySourceChainJet_le hQa hwball hwball' B hQB
    x y z z' t⁻¹ (4*(P:ℝ)) hbase (hyP.trans hP₄) hblocks
  have hD := (hQd _ hwball).trans (mul_le_mul_of_nonneg_left hwB hC)
  have htop := mul_le_mul hD hxy (norm_nonneg _) (mul_nonneg hC (by positivity))
  apply (cylHolder_le_of_jointCylinderHolder Y _ val).trans
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (hY.trans (add_le_add htop le_rfl)) (by norm_num : 0 ≤ (2:ℝ))).trans_eq
    (by ring)

end
end Schauder.Analyticity
