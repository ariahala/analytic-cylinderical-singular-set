import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessOverlapGeometry
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessControlledBase

/-! # Source intersections inside the receiving annular solid -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Uniform smallness in a refined cover of the fixed witness chart domains
controls physical heights throughout the whole radial and axial window.
The angular containment is read from the closed core at radius one and
axial coordinate zero. -/
theorem norm_horizontalHeight_le_of_refined_chartSmall
    {C D : AnnularChartCover A} {parent : Fin D.count → Fin C.count}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {s : ℝ}
    (hCore : ∀ j, unitAnnulusClosedChartCore (n := n) D j (1/2) 2 1 ⊆
      witnessHorizontalDomain C (parent j))
    (hh : ∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h s)
    {p : UnitAnnulusPhysicalBase Γ n} (hp : p ∈ witnessParameterRegion Γ n 2) : ‖h p‖ ≤ s := by
  obtain ⟨t, θ, y⟩ := p
  obtain ⟨j, q, hq, rfl⟩ := D.covers θ
  have hCenter : ((1 : ℝ),q,(0 : Vec n)) ∈ unitAnnulusClosedChartCore D j (1/2) 2 1 :=
    ⟨⟨by norm_num, by norm_num⟩, ball_subset_closedBall hq, mem_closedBall_self zero_le_one⟩
  exact (hh j).2.1 (t,q,y) ⟨hp.1, (hCore j hCenter).2.1, mem_ball_zero_iff.mpr hp.2⟩

/-- A small forward rotation also gives a pointwise estimate on its inverse,
with respect to the maximum norm on split coordinates. -/
theorem norm_inverseSpineRotation_sub_le_of_rotation_small
    {L : Vec n →L[ℝ] Vec d} (hL : ‖spineRotationCLM L - 1‖ ≤ 1/32)
    (x : Vec d × Vec n) : ‖inverseSpineRotation L x - x‖ ≤ ‖x‖/16 := by
  let q := inverseSpineRotation L x
  have hQ : (spineRotationCLM L - 1) q = x - q := by
    rw [sub_apply, spineRotationCLM_apply, one_apply_eq_self]
    exact congrArg (· - q) (spineRotation_inverseSpineRotation L x)
  have hE : ‖x-q‖ ≤ 1/32 * ‖q‖ := by
    rw [← hQ]
    exact ((spineRotationCLM L - 1).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hTri : ‖q‖ ≤ ‖x-q‖ + ‖x‖ := by
    simpa only [sub_sub_cancel, add_comm] using norm_sub_le x (x-q)
  change ‖q-x‖ ≤ _
  rw [norm_sub_rev]
  linarith only [hE, hTri, norm_nonneg x]

/-- A near-model point in overlapping normalized base balls lies in the second
aligned solid. Only the height at the source preimage and the size of the
change of reference center enter this estimate. -/
theorem inverseSpineRotation_mem_annularSolid_of_horizontal_overlap
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {u : UnitAnnulusPhysicalBase Γ n → Vec d} {θ φ : Γ} {z : Vec d}
    {a : Vec d} {b y : Vec n} {r s c η : ℝ} {L : Vec n →L[ℝ] Vec d}
    (hc : 0 < c) (hc' : c ≤ 2)
    (he₀ : (r,y) ∈ ball ((1,0) : ℝ × Vec n) (1/8))
    (he₁ : (c*r,b+c•y) ∈ ball ((1,0) : ℝ × Vec n) (1/8))
    (hη : η ≤ 1/64) (hz : (s,φ,z) ∈ ball (unitAnnulusPhysicalModel (r,θ,y)) η)
    (ha : ‖a‖ ≤ 1/64) (hu : ‖u (s,φ,y)‖ ≤ 1/64)
    (hL : ‖spineRotationCLM L - 1‖ ≤ 1/32) :
    inverseSpineRotation L ((a,b) + c • unitAnnulusHorizontalGraph u (s,φ,y)) ∈ annularSolid 1 := by
  change max (dist r 1) (dist y 0) < 1/8 at he₀
  change max (dist (c*r) 1) (dist (b+c•y) 0) < 1/8 at he₁
  simp only [max_lt_iff, Real.dist_eq, abs_lt, dist_zero_right] at he₀ he₁
  have hs : |s-r| < η := (le_max_left (dist s r) _).trans_lt hz
  have hsr := abs_lt.mp hs
  have hs₀ : 0 ≤ s := by linarith only [he₀.1.1, hsr.1, hη]
  let P := (a,b) + c • unitAnnulusHorizontalGraph u (s,φ,y)
  have hE : dist P.1 ((c*s) • φ.val) ≤ 3/64 := by
    have heq : P.1 - (c*s) • φ.val = a + c • u (s,φ,y) := by
      change a + c • (s • φ.val + u (s,φ,y)) - (c*s) • φ.val = _
      rw [smul_add, smul_smul]
      abel
    rw [dist_eq_norm, heq]
    have hsm : ‖c • u (s,φ,y)‖ ≤ 2*(1/64) := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul hc' hu (norm_nonneg _) (by norm_num)
    exact (norm_add_le ..).trans (by linarith only [ha,hsm])
  have hRad : |‖P.1‖-c*s| ≤ 3/64 := by
    have h := (abs_norm_sub_norm_le P.1 ((c*s) • φ.val)).trans hE
    simpa only [norm_smul, hsphere, mul_one, Real.norm_of_nonneg (mul_nonneg hc.le hs₀)] using h
  have hScaled : |c*s-c*r| ≤ 2*(1/64) := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul hc' (hs.le.trans hη) (abs_nonneg _) (by norm_num)
  have hR := abs_le.mp hRad
  have hS := abs_le.mp hScaled
  have hSize : ‖P‖ ≤ 2 := by
    change max ‖P.1‖ ‖b+c•y‖ ≤ 2
    exact max_le (by linarith only [hR.2,hS.2,he₁.1.2]) (by linarith only [he₁.2])
  have hPert := norm_inverseSpineRotation_sub_le_of_rotation_small hL P
  have hFst := (norm_fst_le (inverseSpineRotation L P - P)).trans hPert
  have hSnd := (norm_snd_le (inverseSpineRotation L P - P)).trans hPert
  have hF := (abs_norm_sub_norm_le (inverseSpineRotation L P).1 P.1).trans hFst
  have hA := (norm_sub_norm_le (inverseSpineRotation L P).2 P.2).trans hSnd
  change ‖(inverseSpineRotation L P).2‖ - ‖b+c•y‖ ≤ _ at hA
  obtain ⟨hFl,hFu⟩ := abs_le.mp hF
  change 1/2 < ‖(inverseSpineRotation L P).1‖ ∧
    ‖(inverseSpineRotation L P).1‖ < 2*1 ∧ ‖(inverseSpineRotation L P).2‖ < 2*1
  exact ⟨by linarith only [hFl,hSize,hR.1,hS.1,he₁.1.1],
    by linarith only [hFu,hSize,hR.2,hS.2,he₁.1.2],
    by linarith only [hA,hSize,he₁.2]⟩

/-- Recover a horizontal parameter from the localized support identity of the
very graph whose rotated image defines the receiving patch. -/
theorem mem_horizontalImage_of_mem_support_of_localized_graph
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o P : Vec d × Vec n}
    {S : Set (Vec d × Vec n)} {ρ : ℝ} {v w : UnitAnnulusPhysicalBase Γ n → Vec d}
    (hρ : 0 < ρ)
    (hImage : unitAnnulusHorizontalGraph v '' witnessParameterRegion Γ n 2 =
      ((fun p => spineRotation L (rescaledSimonGraph Θ w p)) '' witnessParameterRegion Γ n 3) ∩
        {x | ‖x.2‖ < 2})
    (hCover : ((fun x => inverseSpineRotation L (x-o)) '' S) ∩ annularSolid ρ ⊆
      (fun p => ρ • rescaledSimonGraph Θ w p) '' witnessParameterRegion Γ n 3)
    (hS : o + ρ • P ∈ S) (hSolid : inverseSpineRotation L P ∈ annularSolid 1)
    (hAx : ‖P.2‖ < 2) :
    ∃ q ∈ witnessParameterRegion Γ n 2, unitAnnulusHorizontalGraph v q = P := by
  let Q := inverseSpineRotation L P
  have hMem : ρ • Q ∈ (fun x => inverseSpineRotation L (x-o)) '' S := by
    refine ⟨o + ρ • P, hS, ?_⟩
    change inverseSpineRotation L ((o + ρ • P) - o) = ρ • Q
    rw [add_sub_cancel_left, ← inverseSpineRotationCLM_apply, map_smul, inverseSpineRotationCLM_apply]
  have hScaled : ρ • Q ∈ annularSolid ρ := by
    change 1/2 < ‖Q.1‖ ∧ ‖Q.1‖ < 2*1 ∧ ‖Q.2‖ < 2*1 at hSolid
    change ρ/2 < ‖ρ • Q.1‖ ∧ ‖ρ • Q.1‖ < 2*ρ ∧ ‖ρ • Q.2‖ < 2*ρ
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ.le]
    constructor
    · linarith only [mul_lt_mul_of_pos_left hSolid.1 hρ]
    · exact ⟨by linarith only [mul_lt_mul_of_pos_left hSolid.2.1 hρ],
        by linarith only [mul_lt_mul_of_pos_left hSolid.2.2 hρ]⟩
  obtain ⟨p, hp, hEq⟩ := hCover ⟨hMem,hScaled⟩
  have hpQ : rescaledSimonGraph Θ w p = Q :=
    (smul_right_injective (Vec d × Vec n) hρ.ne') hEq
  change P ∈ unitAnnulusHorizontalGraph v '' witnessParameterRegion Γ n 2
  rw [hImage]
  exact ⟨⟨p, hp, (congrArg (spineRotation L) hpQ).trans (spineRotation_inverseSpineRotation L P)⟩, hAx⟩

/-- The receiving horizontal height is obtained from an aligned graph whose
controlled parameters cover the support in the aligned solid. Both image
statements refer to one aligned height. -/
def HasLocalizedHorizontalSimonImage (Θ : Γ → Vec d) (L : Vec n →L[ℝ] Vec d)
    (o : Vec d × Vec n) (S : Set (Vec d × Vec n)) (ρ : ℝ)
    (h : UnitAnnulusPhysicalBase Γ n → Vec d) : Prop :=
  ∃ w : UnitAnnulusPhysicalBase Γ n → Vec d,
    unitAnnulusHorizontalGraph h '' witnessParameterRegion Γ n 2 =
      ((fun p => spineRotation L (rescaledSimonGraph Θ w p)) '' witnessParameterRegion Γ n 3) ∩
        {x | ‖x.2‖ < 2} ∧
    ((fun x => inverseSpineRotation L (x-o)) '' S) ∩ annularSolid ρ ⊆
      (fun p => ρ • rescaledSimonGraph Θ w p) '' witnessParameterRegion Γ n 3

/-- A height bound on preimages of the solid supplies both target image
relations, using the identical aligned witness for the two statements. -/
theorem RescaledSimonAnnulus.horizontal_images_of_solid_height_bound
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d}
    {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ} {W w}
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ θ, ‖Θ θ‖ = 1) {C : AnnularChartCover A}
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2))
    (hHeight : ∀ p ∈ W, ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ → ‖w p‖ ≤ 1/8) :
    let v := witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)
    unitAnnulusHorizontalGraph v '' witnessParameterRegion Γ n 2 =
      ((fun p => spineRotation L (rescaledSimonGraph Θ w p)) '' witnessParameterRegion Γ n 3) ∩
        {x | ‖x.2‖ < 2} ∧
    S ∩ annularSolid ρ ⊆ (fun p => ρ • rescaledSimonGraph Θ w p) '' witnessParameterRegion Γ n 3 := by
  refine ⟨?_, hw.support_inter_subset_image_controlled_of_height_bound hρ hΘ hHeight⟩
  let D := witnessRotatedGraphError (spineRotationCLM L) Θ w
  have hFun : witnessPhysicalGraph D = fun p => spineRotation L (rescaledSimonGraph Θ w p) :=
    funext fun p => (model_add_witnessRotatedGraphError (spineRotationCLM L) Θ w p).trans
      (spineRotationCLM_apply L _)
  change witnessHorizontalGraph D '' _ = _
  rw [witnessHorizontalGraph_image hax, hFun]

/-- A single aligned witness with bounded height at preimages of the solid
has a localized horizontal image after undoing the rotation. -/
theorem RescaledSimonAnnulus.hasLocalizedHorizontalSimonImage
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ} {W w}
    (hw : RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x-o)) '' S)
      ((fun x => inverseSpineRotation L (x-o)) '' Reg) ρ E W w)
    (hρ : 0 < ρ) (hΘ : ∀ θ, ‖Θ θ‖ = 1) {C : AnnularChartCover A}
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2))
    (hHeight : ∀ p ∈ W, ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ → ‖w p‖ ≤ 1/8) :
    HasLocalizedHorizontalSimonImage Θ L o S ρ
      (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) :=
  ⟨w, hw.horizontal_images_of_solid_height_bound hρ hΘ hax hHeight⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 800000 in
/-- On overlapping physical base balls the point obtained from a small source
root lifts to the receiving horizontal graph, inside its root uniqueness ball.
The extra support premise is the restriction of the receiving graph to its
controlled parameters, for the same aligned height defining its horizontal image. -/
theorem horizontal_lift_of_localized_target_graph
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {Θ₀ Θ₁ : Γ → Vec d} {L₀ L₁ : Vec n →L[ℝ] Vec d} {o₀ o₁ : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ₀ ρ₁ E₀ : ℝ}
    {u v : UnitAnnulusPhysicalBase Γ n → Vec d}
    (h₀ : IsHorizontalSimonPatch A Θ₀ L₀ o₀ S Reg ρ₀ E₀ u)
    (h₁ : HasLocalizedHorizontalSimonImage Θ₁ L₁ o₁ S ρ₁ v)
    {θ φ : Γ} {z : Vec d} {a : Vec d} {b y : Vec n} {r s c η δ : ℝ}
    (hρ : 0 < ρ₁) (hc : 0 < c) (hc' : c ≤ 2) (hρ₀ : ρ₀ = ρ₁*c)
    (ho : o₀ = o₁ + ρ₁ • (a,b))
    (he₀ : (r,y) ∈ ball ((1,0) : ℝ × Vec n) (1/8))
    (he₁ : (c*r,b+c•y) ∈ ball ((1,0) : ℝ × Vec n) (1/8))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : η ≤ δ/64)
    (hz : (s,φ,z) ∈ ball (unitAnnulusPhysicalModel (r,θ,y)) η)
    (ha : ‖a‖ ≤ δ/64) (hL : ‖spineRotationCLM L₁ - 1‖ ≤ 1/32)
    (hu : ∀ q ∈ witnessParameterRegion Γ n 2, ‖u q‖ ≤ δ/64)
    (hv : ∀ q ∈ witnessParameterRegion Γ n 2, ‖v q‖ ≤ δ/64) :
    ∃ (s' : ℝ) (φ' : Γ),
      (s',φ',c • z) ∈ ball (unitAnnulusPhysicalModel (c*r,θ,b+c•y)) δ ∧
      unitAnnulusHorizontalGraph v (s',φ',b+c•y) =
        (a,b) + c • unitAnnulusHorizontalGraph u (s,φ,y) := by
  obtain ⟨w, hImage, hCover⟩ := h₁
  obtain ⟨hRad₀, hAx₀⟩ : |r-1| < 1/8 ∧ ‖y‖ < 1/8 := by
    simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right, max_lt_iff] using he₀
  obtain ⟨hRad₁, hAx₁⟩ : |c*r-1| < 1/8 ∧ ‖b+c•y‖ < 1/8 := by
    simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right, max_lt_iff] using he₁
  have hs : |s-r| < η := (le_max_left (dist s r) _).trans_lt hz
  have hδ64 : δ/64 ≤ 1/64 := by linarith only [hδ']
  have hp : (s,φ,y) ∈ witnessParameterRegion Γ n 2 :=
    ⟨⟨by linarith only [(abs_lt.mp hRad₀).1, (abs_lt.mp hs).1, hη, hδ64],
      by linarith only [(abs_lt.mp hRad₀).2, (abs_lt.mp hs).2, hη, hδ64]⟩,
      by linarith only [hAx₀]⟩
  let H := unitAnnulusHorizontalGraph u (s,φ,y)
  let P := (a,b) + c • H
  have hS : o₁ + ρ₁ • P ∈ S := by
    have hFrame : o₁ + ρ₁ • P = o₀ + ρ₀ • H := by
      rw [ho, hρ₀, ← smul_smul, add_assoc, ← smul_add]
    rw [hFrame]
    exact (h₀.2.1 _ hp).1
  have hSolid : inverseSpineRotation L₁ P ∈ annularSolid 1 :=
    inverseSpineRotation_mem_annularSolid_of_horizontal_overlap (u := u) (s := s) (φ := φ)
      (z := z) (θ := θ) (a := a) (L := L₁) hsphere hc hc' he₀ he₁
      (hη.trans hδ64) hz (ha.trans hδ64) ((hu _ hp).trans hδ64) hL
  obtain ⟨⟨t,ψ,y'⟩, hq, hEq⟩ := mem_horizontalImage_of_mem_support_of_localized_graph
    (P := P) (o := o₁) (L := L₁) (Θ := Θ₁) (w := w) (v := v)
    hρ hImage hCover hS hSolid (show ‖b+c•y‖ < 2 by linarith only [hAx₁])
  have hy' : y' = b+c•y := congrArg Prod.snd hEq
  subst y'
  refine ⟨t, ψ, ?_, hEq⟩
  exact mem_modelBall_of_horizontalGraph_eq (z := (s,φ,z)) (y := y) (r := r)
    (u := u) (v := v) (a := a) (b := b) (δ := δ) hsphere hc hc'
    (by linarith only [(abs_lt.mp hRad₀).1])
    (by linarith only [(abs_lt.mp hRad₀).2])
    (by linarith only [(abs_lt.mp hRad₁).1])
    (by linarith only [hq.1.1]) hδ (ball_subset_ball hη hz) ha (hu _ hp) (hv _ hq) hEq

end Schauder.Analyticity
