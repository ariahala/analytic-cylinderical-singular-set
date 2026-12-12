import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalTangentDifference

/-! # Hölder comparison of the witness and tangent graphs on a common chart -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {C : AnnularChartCover A}

/-- The aligned chart domain with room for the inverse of the physical axial coordinate. -/
def witnessAlignedDomain (C : AnnularChartCover A) (i : Fin C.count) :
    Set (ℝ × Vec l × Vec n) :=
  Ioo (1 / 3) 3 ×ˢ (ball (C.center i) (C.radius i) ×ˢ ball 0 3)

/-- The full inverse substitution, expressed in the fixed angular chart. -/
def witnessAxialSubstitutionChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (G : ℝ × Γ × Vec n → Vec n) (p : ℝ × Vec l × Vec n) : ℝ × Vec l × Vec n :=
  (p.1, p.2.1, witnessAxialChart A i (witnessAxialInverse G) p)

/-- Pull a full physical horizontal graph back to the fixed angular chart. -/
abbrev simonHorizontalGraphChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (g : ℝ × Γ × Vec n → Vec d × Vec n) (p : ℝ × Vec l × Vec n) : Vec d × Vec n :=
  witnessErrorChart A i g p

/-- The common physical chart admits Hölder estimates for both full graphs and
for their difference, with the latter proportional to the aligned height bound.
The constant is chosen from the order and the three jet bounds. -/
theorem exists_simonHorizontalGraphChart_holderBound (N : ℕ) (D M H : ℝ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d} {w : ℝ × Γ × Vec n → Vec d}
        (i : Fin C.count) {γ ε : ℝ},
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε → ε ≤ 1 → ‖L‖ ≤ 1 → ‖spineRotationCLM L‖ ≤ 2 →
      let E := witnessRotatedGraphError (spineRotationCLM L) Θ w
      let G := fun q => (E q).2
      let S := witnessHorizontalDomain C i
      let T := witnessAlignedDomain C i
      let V := witnessAxialSubstitutionChart A (C.index i) G
      let u := unitAnnulusHorizontalChartField A (C.index i) w
      let m := simonModelChart (n := n) A (C.index i) Θ
      WitnessAxialSmall C G →
      (∀ p ∈ S, ∀ j, 1 ≤ j → j ≤ N + 1 → ‖iteratedFDeriv ℝ j V p‖ ≤ D) →
      (∀ p ∈ S, ContDiffAt ℝ ∞ m p) →
      (∀ p ∈ S, ∀ j ≤ N + 1, ‖iteratedFDeriv ℝ j m p‖ ≤ M) →
      (∀ p ∈ T, ContDiffAt ℝ ∞ u p) →
      (∀ p ∈ T, ∀ j ≤ N + 1, ‖iteratedFDeriv ℝ j u p‖ ≤ H * ε) →
      let witness := simonHorizontalGraphChart A (C.index i) (witnessHorizontalGraph E)
      let tangent := simonHorizontalGraphChart A (C.index i) (tangentHorizontalGraph L Θ)
      HorizontalHolderBound S witness N γ B ∧
        HorizontalHolderBound S tangent N γ B ∧
        HorizontalHolderBound S (witness - tangent) N γ (B * ε) := by
  let X := ℝ × Vec l × Vec n
  let P := Vec d × Vec n
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ X := Prod.continuousSMul
  let : ContinuousSMul ℝ P := Prod.continuousSMul
  let D' := max 1 D
  let K : ℝ := 4 * (N + 1).factorial * D' ^ (N + 1) * H
  let B₀ := 5 * M + K
  have hD' : 1 ≤ D' := le_max_left _ _
  have hD : D ≤ D' := le_max_right _ _
  have hD₀ := zero_le_one.trans hD'
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  refine ⟨2 * B₀, by positivity, ?_⟩
  intro L Θ w i γ ε hγ hγ₁ hε hε₁ hL hR E G S T V u m hax hV hm hmJ hu huJ witness tangent
  have hS : IsOpen S := isOpen_witnessHorizontalDomain C i
  have hT : IsOpen T := isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)
  have hSc : Convex ℝ S := (convex_Ioo _ _).prod ((convex_ball _ _).prod (convex_ball _ _))
  have hpbase {p : X} (hp : p ∈ S) : p.1 ∈ Ioo (1 / 3) 3 ∧ ‖p.2.2‖ < 2 :=
    ⟨hp.1, by simpa only [mem_ball, dist_zero_right] using hp.2.2⟩
  have hmaps : MapsTo V S T := by
    intro p hp
    have hz := (witnessAxialInverse_spec hax (hpbase hp).1
      (A.param (C.index i) p.2.1) (hpbase hp).2).1
    refine ⟨hp.1, hp.2.1, ?_⟩
    change witnessAxialInverse G (p.1, A.param (C.index i) p.2.1, p.2.2) ∈ ball 0 3
    exact mem_ball_zero_iff.mpr hz
  have hVs (p : X) (hp : p ∈ S) : ContDiffAt ℝ ∞ V p :=
    (witnessAxialInverse_substitution hax i p (hpbase hp).1
      (ball_subset_closedBall hp.2.1) (hpbase hp).2).1
  let I : Vec d →L[ℝ] P := ContinuousLinearMap.inl ℝ (Vec d) (Vec n)
  let F := I.comp (tangentHorizontalLinearMap L)
  let defect : X → P := F ∘ (u ∘ V)
  have hF : ‖F‖ ≤ 4 := calc
    _ ≤ ‖I‖ * ‖tangentHorizontalLinearMap L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 4 := mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ (Vec d) (Vec n))
      (norm_tangentHorizontalLinearMap_le_four hL hR) (norm_nonneg _) zero_le_one
    _ = 4 := by norm_num
  have hdef (p : X) (hp : p ∈ S) : ContDiffAt ℝ ∞ defect p :=
    F.contDiff.contDiffAt.comp p ((hu (V p) (hmaps hp)).comp p (hVs p hp))
  have hdefJ (j : ℕ) (hj : j ≤ N + 1) (p : X) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j defect p‖ ≤ K * ε := by
    have h := norm_iteratedFDeriv_linear_comp_on F hS hT
      (fun x hx => (hVs x hx).contDiffWithinAt) (fun x hx => (hu x hx).contDiffWithinAt)
      hmaps hp hj (mul_nonneg hH hε) hD' (huJ (V p) (hmaps hp))
      (fun j h₁ h₂ => (hV p hp j h₁ h₂).trans hD)
    calc
      _ ≤ (‖F‖ * (N + 1).factorial * D' ^ (N + 1)) * (H * ε) := h
      _ ≤ (4 * (N + 1).factorial * D' ^ (N + 1)) * (H * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hF (by positivity)) (pow_nonneg hD₀ _))
          (mul_nonneg hH hε)
      _ = _ := by dsimp only [K]; ring
  have htEq : tangent = (tangentHorizontalGraphLinearMap L) ∘ m := by
    funext p
    exact tangentHorizontalGraph_eq_graphLinearMap L Θ (p.1, A.param (C.index i) p.2.1, p.2.2)
  have ht (p : X) (hp : p ∈ S) : ContDiffAt ℝ ∞ tangent p := by
    rw [htEq]
    exact (tangentHorizontalGraphLinearMap L).contDiff.contDiffAt.comp p (hm p hp)
  have htJ (j : ℕ) (hj : j ≤ N + 1) (p : X) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j tangent p‖ ≤ 5 * M := by
    rw [htEq]
    exact ((tangentHorizontalGraphLinearMap L).norm_iteratedFDeriv_comp_left (hm p hp)
      (by simp)).trans
        (mul_le_mul (norm_tangentHorizontalGraphLinearMap_le_five hL hR) (hmJ p hp j hj)
          (norm_nonneg _) (by norm_num))
  have heq : EqOn (witness - tangent) defect S := by
    intro p hp
    let q : ℝ × Γ × Vec n := (p.1, A.param (C.index i) p.2.1, p.2.2)
    have hq : q ∈ witnessParameterRegion Γ n 2 := hpbase hp
    have hd := witnessHorizontalHeight_sub_tangentHorizontalHeight hax hq
    refine Prod.ext ?_ (sub_self q.2.2)
    change q.1 • q.2.1.val + witnessHorizontalHeight E q - (tangentHorizontalGraph L Θ q).1 =
      tangentHorizontalLinearMap L (u (V p))
    change witnessHorizontalHeight E q - ((tangentHorizontalGraph L Θ q).1 - q.1 • q.2.1.val) =
      tangentHorizontalLinearMap L (u (V p)) at hd
    rw [← hd]
    abel
  have hevent (p : X) (hp : p ∈ S) : (witness - tangent) =ᶠ[𝓝 p] defect := by
    filter_upwards [hS.mem_nhds hp] with q hq using heq hq
  have heventW (p : X) (hp : p ∈ S) : witness =ᶠ[𝓝 p] tangent + defect := by
    filter_upwards [hevent p hp] with q hq
    exact (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)
  have hw (p : X) (hp : p ∈ S) : ContDiffAt ℝ ∞ witness p :=
    ((ht p hp).add (hdef p hp)).congr_of_eventuallyEq (heventW p hp)
  have hd (p : X) (hp : p ∈ S) : ContDiffAt ℝ ∞ (witness - tangent) p :=
    (hdef p hp).congr_of_eventuallyEq (hevent p hp)
  have hwJ (j : ℕ) (hj : j ≤ N + 1) (p : X) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j witness p‖ ≤ B₀ := by
    have hjTop : (j : ℕ∞ω) ≤ ∞ := by simp
    rw [((heventW p hp).iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_add_apply ((ht p hp).of_le hjTop) ((hdef p hp).of_le hjTop)]
    exact (norm_add_le _ _).trans (add_le_add (htJ j hj p hp)
      ((hdefJ j hj p hp).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hK)))
  have hdJ (j : ℕ) (hj : j ≤ N + 1) (p : X) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j (witness - tangent) p‖ ≤ B₀ * ε := by
    rw [((hevent p hp).iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hdefJ j hj p hp).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 5 * M)) hε)
  refine ⟨horizontalHolderBound_of_succ hSc hw hB₀ hγ hγ₁ hwJ,
    horizontalHolderBound_of_succ hSc ht hB₀ hγ hγ₁
      (fun j hj p hp => (htJ j hj p hp).trans (le_add_of_nonneg_right hK)), ?_⟩
  rw [mul_assoc]
  exact horizontalHolderBound_of_succ hSc hd (mul_nonneg hB₀ hε) hγ hγ₁ hdJ

end

end Schauder.Analyticity
