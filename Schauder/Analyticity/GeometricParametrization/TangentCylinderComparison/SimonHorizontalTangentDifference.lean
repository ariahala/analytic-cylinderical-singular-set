import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessGraphBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalParametrization
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation

/-! # Subtracting the tangent cylinder in physical horizontal coordinates -/

namespace Schauder.Analyticity

open Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {C : AnnularChartCover A}

/-- The physical horizontal displacement of a rotated transverse vector, measured
from the tilted spine at the same physical axial coordinate. -/
def tangentHorizontalLinearMap (L : Vec n →L[ℝ] Vec d) : Vec d →L[ℝ] Vec d :=
  ((ContinuousLinearMap.fst ℝ (Vec d) (Vec n)) -
      L.comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec n))).comp
    ((spineRotationCLM L).comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec n)))

theorem tangentHorizontalLinearMap_apply (L : Vec n →L[ℝ] Vec d) (x : Vec d) :
    tangentHorizontalLinearMap L x =
      (spineRotationCLM L (x, 0)).1 - L (spineRotationCLM L (x, 0)).2 :=
  rfl

@[simp] theorem horizontalStraighteningMap_tangentHorizontalLinearMap
    (L : Vec n →L[ℝ] Vec d) (x : Vec d) :
    horizontalStraighteningMap L (tangentHorizontalLinearMap L x) = x := by
  rw [tangentHorizontalLinearMap_apply, spineRotationCLM_apply]
  exact horizontalStraighteningMap_spineRotation L (x, 0)

/-- Removing the tilted spine displacement from a rotated point eliminates the
aligned axial variable. -/
theorem spineRotationCLM_fst_sub_apply_snd (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    (spineRotationCLM L p).1 - L (spineRotationCLM L p).2 = tangentHorizontalLinearMap L p.1 := by
  apply horizontalStraighteningMap_injective L
  rw [horizontalStraighteningMap_tangentHorizontalLinearMap, spineRotationCLM_apply]
  exact horizontalStraighteningMap_spineRotation L p

theorem norm_tangentHorizontalLinearMap_le_four {L : Vec n →L[ℝ] Vec d}
    (hL : ‖L‖ ≤ 1) (hR : ‖spineRotationCLM L‖ ≤ 2) :
    ‖tangentHorizontalLinearMap L‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let p := spineRotationCLM L (x, 0)
  have hp : ‖p‖ ≤ 2 * ‖x‖ := by
    have hx : ‖(x, (0 : Vec n))‖ = ‖x‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
    calc
      ‖p‖ ≤ ‖spineRotationCLM L‖ * ‖(x, (0 : Vec n))‖ := (spineRotationCLM L).le_opNorm _
      _ ≤ 2 * ‖x‖ := by rw [hx]; exact mul_le_mul_of_nonneg_right hR (norm_nonneg x)
  have hLp : ‖L p.2‖ ≤ ‖p‖ := calc
    _ ≤ ‖L‖ * ‖p.2‖ := L.le_opNorm _
    _ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ ‖p‖ := by rw [one_mul]; exact norm_snd_le p
  rw [tangentHorizontalLinearMap_apply]
  change ‖p.1 - L p.2‖ ≤ 4 * ‖x‖
  exact (norm_sub_le _ _).trans ((add_le_add (norm_fst_le p) hLp).trans (by linarith only [hp]))

/-- The linear change from the aligned transverse and physical axial
coordinates to the two physical coordinates. -/
def tangentHorizontalGraphLinearMap (L : Vec n →L[ℝ] Vec d) :
    (Vec d × Vec n) →L[ℝ] (Vec d × Vec n) :=
  let P := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  let Q := ContinuousLinearMap.snd ℝ (Vec d) (Vec n)
  (L.comp Q + (tangentHorizontalLinearMap L).comp P).prod Q

theorem norm_tangentHorizontalGraphLinearMap_le_five {L : Vec n →L[ℝ] Vec d}
    (hL : ‖L‖ ≤ 1) (hR : ‖spineRotationCLM L‖ ≤ 2) :
    ‖tangentHorizontalGraphLinearMap L‖ ≤ 5 := by
  let P := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  let Q := ContinuousLinearMap.snd ℝ (Vec d) (Vec n)
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (Vec d) (Vec n)
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (Vec d) (Vec n)
  have hA := norm_tangentHorizontalLinearMap_le_four hL hR
  change ‖(L.comp Q + (tangentHorizontalLinearMap L).comp P).prod Q‖ ≤ 5
  rw [ContinuousLinearMap.opNorm_prod]
  apply max_le
  · refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (by norm_num : 1 + 4 ≤ (5 : ℝ)))
    · calc
        ‖L.comp Q‖ ≤ ‖L‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul hL hQ (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    · calc
        ‖(tangentHorizontalLinearMap L).comp P‖ ≤
            ‖tangentHorizontalLinearMap L‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 4 * 1 := mul_le_mul hA hP (norm_nonneg _) (by norm_num)
        _ = 4 := mul_one _
  · exact hQ.trans (by norm_num)

/-- The tangent cylinder in physical horizontal coordinates, at the same radial
and angular labels as the annular witness. -/
def tangentHorizontalGraph (L : Vec n →L[ℝ] Vec d) (Θ : Γ → Vec d)
    (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (L p.2.2 + tangentHorizontalLinearMap L (p.1 • Θ p.2.1), p.2.2)

theorem tangentHorizontalGraph_eq_graphLinearMap (L : Vec n →L[ℝ] Vec d)
    (Θ : Γ → Vec d) (p : ℝ × Γ × Vec n) :
    tangentHorizontalGraph L Θ p =
      tangentHorizontalGraphLinearMap L (p.1 • Θ p.2.1, p.2.2) :=
  rfl

/-- The tangent graph's transverse height over the fixed model point. -/
def tangentHorizontalHeight (L : Vec n →L[ℝ] Vec d) (Θ : Γ → Vec d)
    (p : ℝ × Γ × Vec n) : Vec d :=
  (tangentHorizontalGraph L Θ p).1 - p.1 • p.2.1.val

theorem tangentHorizontalGraph_eq (L : Vec n →L[ℝ] Vec d) (Θ : Γ → Vec d)
    (p : ℝ × Γ × Vec n) :
    tangentHorizontalGraph L Θ p = (p.1 • p.2.1.val + tangentHorizontalHeight L Θ p, p.2.2) := by
  refine Prod.ext ?_ rfl
  change _ = _ + (_ - _)
  abel

theorem inverseSpineRotation_tangentHorizontalGraph_fst (L : Vec n →L[ℝ] Vec d)
    (Θ : Γ → Vec d) (p : ℝ × Γ × Vec n) :
    (inverseSpineRotation L (tangentHorizontalGraph L Θ p)).1 = p.1 • Θ p.2.1 := by
  change horizontalStraighteningMap L
    (L p.2.2 + tangentHorizontalLinearMap L (p.1 • Θ p.2.1) - L p.2.2) = _
  rw [add_sub_cancel_left, horizontalStraighteningMap_tangentHorizontalLinearMap]

/-- At the true link direction, the positive-radius horizontal graph and the
tilted spine together parametrize the centered cylinder. -/
theorem centeredCylinder_eq_spine_union_tangentHorizontalGraph_image
    (L : Vec n →L[ℝ] Vec d) (v : NormalSection Γ) :
    centeredCylinder L v =
      range (fun y : Vec n => (L y, y)) ∪
        tangentHorizontalGraph L (linkDirection v) '' {p : ℝ × Γ × Vec n | 0 < p.1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have he : (spineRotation L p).1 =
        L (spineRotation L p).2 + tangentHorizontalLinearMap L p.1 := by
      have h := spineRotationCLM_fst_sub_apply_snd L p
      rw [spineRotationCLM_apply] at h
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    rcases hp.1 with hp0 | ⟨t, ⟨_, θ, rfl⟩, ht, hpθ⟩
    · left
      refine ⟨(spineRotation L p).2, Prod.ext ?_ rfl⟩
      rw [he]
      change p.1 = (0 : Vec d) at hp0
      rw [hp0, map_zero, add_zero]
    · right
      refine ⟨(t, θ, (spineRotation L p).2), ht, Prod.ext ?_ rfl⟩
      change p.1 = t • linkDirection v θ at hpθ
      rw [he, hpθ]
      rfl
  · rintro (⟨y, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨inverseSpineRotation L (L y, y), ⟨Or.inl ?_, mem_univ _⟩,
        spineRotation_inverseSpineRotation L (L y, y)⟩
      change horizontalStraighteningMap L (L y - L y) = 0
      rw [sub_self, map_zero]
    · let q := tangentHorizontalGraph L (linkDirection v) p
      refine ⟨inverseSpineRotation L q, ⟨Or.inr ?_, mem_univ _⟩,
        spineRotation_inverseSpineRotation L q⟩
      exact ⟨p.1, ⟨linkDirection v p.2.1, ⟨p.2.1, rfl⟩⟩, hp,
        inverseSpineRotation_tangentHorizontalGraph_fst L (linkDirection v) p⟩

/-- The horizontal graph with the aligned height set to zero is the tangent
horizontal graph on the entire physical inverse domain. -/
theorem witnessHorizontalGraph_zero_eq_tangentHorizontalGraph
    {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d}
    (hax : WitnessAxialSmall C
      (fun q => (witnessRotatedGraphError (spineRotationCLM L) Θ 0 q).2))
    {p : ℝ × Γ × Vec n} (hp : p ∈ witnessParameterRegion Γ n 2) :
    witnessHorizontalGraph (witnessRotatedGraphError (spineRotationCLM L) Θ 0) p =
      tangentHorizontalGraph L Θ p := by
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ 0
  let z := witnessAxialInverse (fun q => (E q).2) p
  have he : witnessHorizontalGraph E p = spineRotationCLM L (p.1 • Θ p.2.1, z) := by
    rw [witnessHorizontalGraph_eq_physical hax hp]
    change _ + E (p.1, p.2.1, z) = _
    simpa only [Pi.zero_apply, add_zero] using
      (model_add_witnessRotatedGraphError (spineRotationCLM L) Θ 0 (p.1, p.2.1, z))
  have hy : (spineRotationCLM L (p.1 • Θ p.2.1, z)).2 = p.2.2 := (congrArg Prod.snd he).symm
  have hx := spineRotationCLM_fst_sub_apply_snd L (p.1 • Θ p.2.1, z)
  rw [hy] at hx
  refine Prod.ext ?_ rfl
  rw [he]
  exact ((sub_eq_iff_eq_add.mp hx).trans (add_comm _ _))

/-- With the same physical axial coordinate in the witness and tangent graph,
their height difference is the horizontal image of the aligned witness height
at its actual inverse parameter. -/
theorem witnessHorizontalHeight_sub_tangentHorizontalHeight
    {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d} {w : ℝ × Γ × Vec n → Vec d}
    (hax : WitnessAxialSmall C
      (fun q => (witnessRotatedGraphError (spineRotationCLM L) Θ w q).2))
    {p : ℝ × Γ × Vec n} (hp : p ∈ witnessParameterRegion Γ n 2) :
    witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w) p -
        tangentHorizontalHeight L Θ p =
      tangentHorizontalLinearMap L
        (w (p.1, p.2.1, witnessAxialInverse
          (fun q => (witnessRotatedGraphError (spineRotationCLM L) Θ w q).2) p)) := by
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ w
  let z := witnessAxialInverse (fun q => (E q).2) p
  let p' := (p.1, p.2.1, z)
  let q := spineRotationCLM L (p.1 • Θ p.2.1 + w p', z)
  have he : witnessHorizontalGraph E p = q := by
    rw [witnessHorizontalGraph_eq_physical hax hp]
    exact model_add_witnessRotatedGraphError (spineRotationCLM L) Θ w p'
  have hy : q.2 = p.2.2 := (congrArg Prod.snd he).symm
  have hx : q.1 - L q.2 = tangentHorizontalLinearMap L (p.1 • Θ p.2.1 + w p') :=
    spineRotationCLM_fst_sub_apply_snd L _
  have hfst : p.1 • p.2.1.val + witnessHorizontalHeight E p = q.1 := congrArg Prod.fst he
  rw [hy, map_add] at hx
  change witnessHorizontalHeight E p -
    (L p.2.2 + tangentHorizontalLinearMap L (p.1 • Θ p.2.1) - p.1 • p.2.1.val) =
      tangentHorizontalLinearMap L (w p')
  calc
    _ = q.1 - L p.2.2 - tangentHorizontalLinearMap L (p.1 • Θ p.2.1) := by
      rw [← hfst]
      abel
    _ = _ := by rw [hx, add_sub_cancel_left]

/-- Straightening the common-coordinate physical height difference recovers
the original aligned height at the witness's inverse parameter. -/
theorem horizontalStraighteningMap_witnessHorizontalHeight_sub_tangentHorizontalHeight
    {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d} {w : ℝ × Γ × Vec n → Vec d}
    (hax : WitnessAxialSmall C
      (fun q => (witnessRotatedGraphError (spineRotationCLM L) Θ w q).2))
    {p : ℝ × Γ × Vec n} (hp : p ∈ witnessParameterRegion Γ n 2) :
    horizontalStraighteningMap L
        (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w) p -
          tangentHorizontalHeight L Θ p) =
      w (p.1, p.2.1, witnessAxialInverse
        (fun q => (witnessRotatedGraphError (spineRotationCLM L) Θ w q).2) p) := by
  rw [witnessHorizontalHeight_sub_tangentHorizontalHeight hax hp,
    horizontalStraighteningMap_tangentHorizontalLinearMap]

/-- The exact tangent graph is small on the same open horizontal charts as the
zero-height comparison witness. -/
theorem tangentHorizontalHeight_chartSmall_of_zeroError
    {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d} {a : ℝ}
    (he0 : WitnessErrorSmall C (witnessRotatedGraphError (spineRotationCLM L) Θ 0) a)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 1/2) (i : Fin C.count) :
    UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (tangentHorizontalHeight L Θ) (2 * a) := by
  let G := witnessHorizontalDomain (n := n) C i
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ 0
  let t := unitAnnulusHorizontalChartField A (C.index i) (tangentHorizontalHeight L Θ)
  let h := unitAnnulusHorizontalChartField A (C.index i) (witnessHorizontalHeight E)
  have heq : EqOn t h G := by
    intro x hx
    have hp : (x.1, A.param (C.index i) x.2.1, x.2.2) ∈ witnessParameterRegion Γ n 2 :=
      ⟨hx.1, mem_ball_zero_iff.mp hx.2.2⟩
    have hz := witnessHorizontalHeight_sub_tangentHorizontalHeight (he0.axial ha2) hp
    rw [Pi.zero_apply, map_zero] at hz
    exact (sub_eq_zero.mp hz).symm
  have hh := witnessHorizontalHeight_chartSmall he0 ha0 ha2 i
  refine ⟨hh.1.congr heq, ?_, ?_⟩
  · intro p hp
    change ‖t p‖ ≤ 2 * a
    rw [heq hp]
    exact hh.2.1 p hp
  intro p hp
  have hnear : t =ᶠ[nhds p] h := by
    filter_upwards [(isOpen_witnessHorizontalDomain C i).mem_nhds hp] with q hq using heq hq
  change ‖fderiv ℝ t p‖ ≤ 2 * a
  rw [hnear.fderiv_eq]
  exact hh.2.2 p hp

end

end Schauder.Analyticity
