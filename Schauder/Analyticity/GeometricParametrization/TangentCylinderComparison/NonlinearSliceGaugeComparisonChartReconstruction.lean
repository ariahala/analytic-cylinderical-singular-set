import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonReconstruction
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionCover
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionNormal

/-! # Reconstructing the decoded normal height in the coordinates of the slice solver -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open private sliceParameterAngleL norm_sliceParameterAngleL_le_one sliceUnknownNormalL
  exists_compact_normalTransport_jetBound from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionNormal

/-- Decoding the normal component uses a fixed smooth family of linear maps. On a
smaller angular chart it preserves the finite Hölder order of the root and its variation. -/
theorem exists_unitAnnulusDecodedNormal_contDiffAt_holderBound (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hp₀ : p₀ ∈ (A.param i).source) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    ∃ r > 0, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {z : E → X} {γ D : ℝ},
      Convex ℝ S → (∀ e ∈ S, e.2.1.2 ∈ closedBall p₀ r) → 0 ≤ γ → γ ≤ 1 → 0 ≤ D →
      (∀ e ∈ S, ContDiffAt ℝ m z e) → HorizontalHolderBound S z m γ D →
      (∀ e ∈ S, ContDiffAt ℝ m (fun w ↦ unitAnnulusTrialDisplacement A i p₀ w (z w)) e) ∧
      HorizontalHolderBound S (fun e ↦ unitAnnulusTrialDisplacement A i p₀ e (z e)) m γ (C * D) := by
  let E := UnitAnnulusSliceParameters B l d n
  let P : E →L[ℝ] Vec l := sliceParameterAngleL B
  let Q := sliceUnknownNormalL A i p₀
  let T := unitAnnulusBaseNormalCoordinates A i p₀
  obtain ⟨U, hU, hp, _, hT, _⟩ := exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  refine ⟨r, hr, ?_⟩
  intro m
  obtain ⟨M, hM, hMJ⟩ := exists_compact_normalTransport_jetBound A i p₀ hU hT hrU (m+1)
  refine ⟨4 * 2 ^ m * (2 * M) * ‖Q‖, by positivity, ?_⟩
  intro S z γ D hS hangle hγ hγ₁ hD hz hzJ
  have ht (p : Vec l) (hp : p ∈ closedBall p₀ r) : ContDiffAt ℝ ∞ T p :=
    hT.contDiffAt (hU.mem_nhds (hrU hp))
  have htJ : HorizontalHolderBound (closedBall p₀ r) T m γ (2 * M) :=
    horizontalHolderBound_of_succ (convex_closedBall p₀ r) ht hM hγ hγ₁ hMJ
  have hmap : MapsTo P S (closedBall p₀ r) := fun e he ↦ hangle e he
  have hP : ‖P‖ ≤ 1 := norm_sliceParameterAngleL_le_one
  have hA := htJ.comp_linear_contraction P hP hmap (fun p hp ↦ (ht p hp).of_le (by simp))
    hγ (mul_nonneg (by norm_num) hM)
  have hv := hzJ.linear_comp hz Q
  have hF (e : E) (he : e ∈ S) : ContDiffAt ℝ m (T ∘ P) e :=
    ((ht _ (hmap he)).of_le (by simp)).comp e P.contDiff.contDiffAt
  have hV (e : E) (he : e ∈ S) : ContDiffAt ℝ m (Q ∘ z) e := Q.contDiff.contDiffAt.comp e (hz e he)
  refine ⟨fun e he ↦ (hF e he).clm_apply (hV e he), ?_⟩
  rw [mul_assoc (4 * 2 ^ m * (2 * M))]
  exact hA.clm_apply hv hS (mul_nonneg (by norm_num) hM) (mul_nonneg (norm_nonneg Q) hD) hγ hγ₁
    hF hV

/-- The finite Hölder bound for normal decoding, with a constant fixed by the reference chart. -/
theorem exists_unitAnnulusDecodedNormal_holderBound (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hp₀ : p₀ ∈ (A.param i).source) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    ∃ r > 0, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {z : E → X} {γ D : ℝ},
      Convex ℝ S → (∀ e ∈ S, e.2.1.2 ∈ closedBall p₀ r) → 0 ≤ γ → γ ≤ 1 → 0 ≤ D →
      (∀ e ∈ S, ContDiffAt ℝ m z e) → HorizontalHolderBound S z m γ D →
      HorizontalHolderBound S (fun e ↦ unitAnnulusTrialDisplacement A i p₀ e (z e)) m γ (C * D) := by
  obtain ⟨r, hr, h⟩ := exists_unitAnnulusDecodedNormal_contDiffAt_holderBound (B := B) (n := n)
    A i p₀ hsphere hp₀
  refine ⟨r, hr, fun m ↦ ?_⟩
  obtain ⟨C, hC, hdec⟩ := h m
  exact ⟨C, hC, fun hS hangle hγ hγ₁ hD hz hzJ ↦ (hdec hS hangle hγ hγ₁ hD hz hzJ).2⟩

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- Normal decoding is linear in the root at fixed observation coordinates, including
when the two roots came from different horizontal representations. -/
theorem unitAnnulusTrialDisplacement_sub (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (e : UnitAnnulusSliceParameters B l d n) (z₁ z₀ : UnitAnnulusSliceUnknowns A i p₀) :
    unitAnnulusTrialDisplacement A i p₀ e (z₁ - z₀) =
      unitAnnulusTrialDisplacement A i p₀ e z₁ - unitAnnulusTrialDisplacement A i p₀ e z₀ :=
  map_sub (unitAnnulusBaseNormalCoordinates A i p₀ e.2.1.2) _ _

/-- Permute the base, angle and solved trial coordinates into the order of the actual
intersection residual. Both product spaces have the maximum norm. -/
def unitAnnulusGaugeChartPermutation :
    (((ℝ × Vec n) × Vec l) × (Vec d × B)) ≃ₗᵢ[ℝ] UnitAnnulusSliceParameters B l d n where
  toFun w := (w.2.1, (w.2.2, w.1.2), w.1.1)
  invFun e := ((e.2.2, e.2.1.2), e.1, e.2.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' w := by
    simp only [Prod.norm_def]
    ac_rfl

/-- The solver's decoded normal fields evaluated at their respective solved translation
and link parameters obey the full mixed base-and-angle Hölder estimate. The field bounds
are measured in the original slice chart, before the trial parameters are substituted. -/
theorem exists_unitAnnulusSolvedTrialDisplacement_holderBound
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (m : ℕ) (M D Hfield Htrial : ℝ)
    (hM : 0 ≤ M) (hD : 1 ≤ D) (hField : 0 ≤ Hfield) (hTrial : 0 ≤ Htrial) :
    let E := UnitAnnulusSliceParameters B l d n
    let Z := UnitAnnulusSliceUnknowns A i p₀
    let π := unitAnnulusGaugeChartPermutation (B := B) (d := d) (l := l) (n := n)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set ((ℝ × Vec n) × Vec l)} {V : Set (ℝ × Vec n)} {U : Set E}
      (z₀ z₁ : E → Z) (g₀ g₁ : ℝ × Vec n → Vec d × B) {γ a : ℝ},
      let d₀ := fun e ↦ unitAnnulusTrialDisplacement A i p₀ e (z₀ e)
      let d₁ := fun e ↦ unitAnnulusTrialDisplacement A i p₀ e (z₁ e)
      IsOpen S → Convex ℝ S → Convex ℝ U → MapsTo Prod.fst S V →
      MapsTo (fun w ↦ π (w, g₀ w.1)) S U → MapsTo (fun w ↦ π (w, g₁ w.1)) S U →
      0 ≤ γ → γ ≤ 1 → 0 ≤ a →
      (∀ e ∈ U, ContDiffAt ℝ (m + 1 : ℕ) d₀ e) → (∀ e ∈ U, ContDiffAt ℝ m (d₁ - d₀) e) →
      (∀ x ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₀ x) → (∀ x ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₁ x) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ V, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ V, ‖iteratedFDeriv ℝ j g₁ x‖ ≤ D) →
      HorizontalHolderBound U d₀ (m + 1) γ M → HorizontalHolderBound U (d₁ - d₀) m γ (Hfield * a) →
      HorizontalHolderBound V (g₁ - g₀) m γ (Htrial * a) →
      HorizontalHolderBound S (fun w ↦
        let e₀ : E := ((g₀ w.1).1, ((g₀ w.1).2, w.2), w.1)
        let e₁ : E := ((g₁ w.1).1, ((g₁ w.1).2, w.2), w.1)
        unitAnnulusTrialDisplacement A i p₀ e₁ (z₁ e₁) -
          unitAnnulusTrialDisplacement A i p₀ e₀ (z₀ e₀)) m γ (C * a) := by
  let π := unitAnnulusGaugeChartPermutation (B := B) (d := d) (l := l) (n := n)
  let L := π.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := π.toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨C, hC, hrec⟩ := exists_gaugeReconstruction_chart_holderBound (E := ℝ × Vec n)
    (P := Vec l) (X := Vec d × B) (Y := Vec d) m M D Hfield Htrial hM hD hField hTrial
  refine ⟨C, hC, ?_⟩
  intro S V U z₀ z₁ g₀ g₁ γ a d₀ d₁ hS hSc hUc hV hmap₀ hmap₁ hγ hγ₁ ha hd₀ hδd hg₀ hg₁
    hg₀J hg₁J hd₀J hδdJ hδgJ
  have hpre : MapsTo L (L ⁻¹' U) U := fun _ hw ↦ hw
  exact hrec (U := L ⁻¹' U) (d₀ := d₀ ∘ L) (d₁ := d₁ ∘ L) (g₀ := g₀) (g₁ := g₁)
    hS hSc (hUc.linear_preimage L.toLinearMap) hV hmap₀ hmap₁ hγ hγ₁ ha
    (fun p hp ↦ (hd₀ _ (hpre hp)).comp p L.contDiff.contDiffAt)
    (fun p hp ↦ (hδd _ (hpre hp)).comp p L.contDiff.contDiffAt) hg₀ hg₁ hg₀J hg₁J
    (hd₀J.comp_linear_contraction L hL hpre hd₀ hγ hM)
    (hδdJ.comp_linear_contraction L hL hpre hδd hγ (mul_nonneg hField ha)) hδgJ

/-- Combining linear normal decoding with the moving-trial comparison allows all chart
field inputs to be measured directly on the two roots of the intersection equation.
The first root uses order `m+1`; the root difference and the trial difference use order
`m`, including the highest Hölder seminorm. -/
theorem exists_unitAnnulusSolvedRootComparison_holderBound
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hp₀ : p₀ ∈ (A.param i).source) (m : ℕ) (M D Hroot Htrial : ℝ)
    (hM : 0 ≤ M) (hD : 1 ≤ D) (hRoot : 0 ≤ Hroot) (hTrial : 0 ≤ Htrial) :
    let E := UnitAnnulusSliceParameters B l d n
    let Z := UnitAnnulusSliceUnknowns A i p₀
    let π := unitAnnulusGaugeChartPermutation (B := B) (d := d) (l := l) (n := n)
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set ((ℝ × Vec n) × Vec l)} {V : Set (ℝ × Vec n)} {U : Set E}
      (z₀ z₁ : E → Z) (g₀ g₁ : ℝ × Vec n → Vec d × B) {γ a : ℝ},
      IsOpen S → Convex ℝ S → Convex ℝ U → (∀ e ∈ U, e.2.1.2 ∈ closedBall p₀ r) →
      MapsTo Prod.fst S V → MapsTo (fun w ↦ π (w, g₀ w.1)) S U → MapsTo (fun w ↦ π (w, g₁ w.1)) S U →
      0 ≤ γ → γ ≤ 1 → 0 ≤ a →
      (∀ e ∈ U, ContDiffAt ℝ (m + 1 : ℕ) z₀ e) → (∀ e ∈ U, ContDiffAt ℝ m (z₁ - z₀) e) →
      (∀ x ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₀ x) → (∀ x ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₁ x) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ V, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ V, ‖iteratedFDeriv ℝ j g₁ x‖ ≤ D) →
      HorizontalHolderBound U z₀ (m + 1) γ M → HorizontalHolderBound U (z₁ - z₀) m γ (Hroot * a) →
      HorizontalHolderBound V (g₁ - g₀) m γ (Htrial * a) →
      HorizontalHolderBound S (fun w ↦
        let e₀ : E := ((g₀ w.1).1, ((g₀ w.1).2, w.2), w.1)
        let e₁ : E := ((g₁ w.1).1, ((g₁ w.1).2, w.2), w.1)
        unitAnnulusTrialDisplacement A i p₀ e₁ (z₁ e₁) -
          unitAnnulusTrialDisplacement A i p₀ e₀ (z₀ e₀)) m γ (C * a) := by
  obtain ⟨r, hr, hdec⟩ := exists_unitAnnulusDecodedNormal_contDiffAt_holderBound (B := B) (n := n)
    A i p₀ hsphere hp₀
  obtain ⟨K, hK, htop⟩ := hdec (m+1)
  obtain ⟨L, hL, hlow⟩ := hdec m
  obtain ⟨C, hC, hrec⟩ := exists_unitAnnulusSolvedTrialDisplacement_holderBound (B := B) (n := n)
    A i p₀ m (K*M) D (L*Hroot) Htrial (mul_nonneg hK hM) hD (mul_nonneg hL hRoot) hTrial
  refine ⟨r, hr, C, hC, ?_⟩
  intro S V U z₀ z₁ g₀ g₁ γ a hS hSc hUc hangle hV hmap₀ hmap₁ hγ hγ₁ ha hz₀ hδz hg₀ hg₁
    hg₀J hg₁J hz₀J hδzJ hδgJ
  obtain ⟨hd₀, hd₀J⟩ := htop hUc hangle hγ hγ₁ hM hz₀ hz₀J
  obtain ⟨hdiff, hdiffJ⟩ := hlow hUc hangle hγ hγ₁ (mul_nonneg hRoot ha) hδz hδzJ
  simp only [Pi.sub_apply, unitAnnulusTrialDisplacement_sub] at hdiff hdiffJ
  rw [← mul_assoc] at hdiffJ
  exact hrec z₀ z₁ g₀ g₁ hS hSc hUc hV hmap₀ hmap₁ hγ hγ₁ ha hd₀ hdiff hg₀ hg₁ hg₀J hg₁J
    hd₀J hdiffJ hδgJ

end Schauder.Analyticity
