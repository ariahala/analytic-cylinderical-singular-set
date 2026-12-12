import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessNearestSpine

/-! # Reverse transfer from an aligned annular graph to its horizontal witness -/

namespace Schauder.Analyticity

open Set Metric
open scoped InnerProductSpace

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A controlled preimage on the aligned graph underlying the horizontal patch
gives a preimage on that same horizontal patch. -/
theorem IsHorizontalSimonPatch.mem_horizontal_image_of_aligned_preimage
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o X : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ} {h : ℝ × Γ × Vec n → Vec d}
    (hPatch : IsHorizontalSimonPatch A Θ L o S Reg ρ E h)
    (hPreimage : ∀ (W : Set (ℝ × Γ × Vec n)) (w : ℝ × Γ × Vec n → Vec d),
      RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x - o)) '' S)
        ((fun x => inverseSpineRotation L (x - o)) '' Reg) ρ E W w →
      ∃ p ∈ witnessParameterRegion Γ n 3,
        inverseSpineRotation L (X - o) = ρ • rescaledSimonGraph Θ w p ∧
        ‖(spineRotation L (rescaledSimonGraph Θ w p)).2‖ < 2) :
    ∃ q ∈ witnessParameterRegion Γ n 2, X = o + ρ • unitAnnulusHorizontalGraph h q := by
  obtain ⟨W, w, hw, hImage⟩ := hPatch.2.2
  obtain ⟨p, hp, hX, hAxial⟩ := hPreimage W w hw
  have hMem : spineRotation L (rescaledSimonGraph Θ w p) ∈
      unitAnnulusHorizontalGraph h '' witnessParameterRegion Γ n 2 := by
    rw [hImage]
    exact ⟨⟨p, hp, rfl⟩, hAxial⟩
  obtain ⟨q, hq, hEq⟩ := hMem
  refine ⟨q, hq, ?_⟩
  have hDisp : X - o = ρ • unitAnnulusHorizontalGraph h q := by
    calc
      X - o = spineRotation L (inverseSpineRotation L (X - o)) :=
        (spineRotation_inverseSpineRotation L _).symm
      _ = ρ • spineRotation L (rescaledSimonGraph Θ w p) := by
        rw [hX, ← spineRotationCLM_apply, map_smul, spineRotationCLM_apply]
      _ = ρ • unitAnnulusHorizontalGraph h q := by rw [hEq]
  exact sub_eq_iff_eq_add'.mp hDisp

/-- At transverse distance `ρ` and axial coordinate zero, the aligned support
point is regular and has a unique graph parameter in the full annular domain.
That parameter has axial coordinate zero and radial coordinate at most one. -/
theorem RescaledSimonAnnulus.midSphere_preimage
    {Θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
    {W : Set (ℝ × Γ × Vec n)} {w : ℝ × Γ × Vec n → Vec d} {X : Vec d × Vec n}
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ θ, ‖Θ θ‖ = 1) (hX : X ∈ S) (hRad : ‖X.1‖ = ρ) (hAx : X.2 = 0) :
    X ∈ Reg ∧ ∃ p ∈ W, ρ • rescaledSimonGraph Θ w p = X ∧ p.2.2 = 0 ∧ p.1 ≤ 1 ∧
      ∀ q ∈ W, ρ • rescaledSimonGraph Θ w q = X → q = p := by
  have hSolid : X ∈ annularSolid ρ := by
    change ρ / 2 < ‖X.1‖ ∧ ‖X.1‖ < 2 * ρ ∧ ‖X.2‖ < 2 * ρ
    rw [hRad, hAx, norm_zero]
    exact ⟨by linarith only [hρ], by linarith only [hρ], by linarith only [hρ]⟩
  have hMem : X ∈ (fun p => ρ • rescaledSimonGraph Θ w p) '' W :=
    (show X ∈ ((fun p => ρ • rescaledSimonGraph Θ w p) '' W) ∩ annularSolid ρ from
      hw.image_inter.symm ▸ (show X ∈ S ∩ annularSolid ρ from ⟨hX, hSolid⟩)).1
  obtain ⟨p, hp, hGraph⟩ := hMem
  refine ⟨hw.reg ⟨hX, hSolid⟩, p, hp, hGraph, ?_, ?_, ?_⟩
  · have h : ρ • p.2.2 = 0 := (congrArg Prod.snd hGraph).trans hAx
    exact (smul_eq_zero.mp h).resolve_left hρ.ne'
  · let v := p.1 • Θ p.2.1 + w p
    have hNorm : ρ * ‖v‖ = ρ := by
      have hFirst : ρ • v = X.1 := congrArg Prod.fst hGraph
      calc
        ρ * ‖v‖ = ‖ρ • v‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
        _ = ρ := (congrArg norm hFirst).trans hRad
    have hv : ‖v‖ = 1 := (mul_left_cancel₀ hρ.ne') (hNorm.trans (mul_one ρ).symm)
    have hOrth : ⟪Θ p.2.1, w p⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_insert _ _)) (hw.normal p hp)
    have hInner : ⟪Θ p.2.1, v⟫_ℝ = p.1 := by
      simp only [v, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hΘ, one_pow, mul_one, hOrth, add_zero]
    simpa only [hInner, abs_of_pos (hw.radial_pos p hp), hΘ, hv, one_mul] using
      abs_real_inner_le_norm (Θ p.2.1) v
  · intro q hq hqGraph
    apply hw.injOn hq hp
    have hScaled := hqGraph.trans hGraph.symm
    exact (smul_right_injective (Vec d × Vec n) hρ.ne') hScaled


/-- In a small box, the points of the support outside the density stratum are
regular. This uses the aligned annulus at a nearest stratum point. -/
theorem SimonData.mem_regularSet_of_mem_support_small_box_of_not_mem_stratum
    {k : ℕ} {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
    {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τ C ε : ℝ}
    {bound : ℕ → ℝ → ℝ} (h : SimonData chart M Φ b σ τ C ε bound)
    (hτ : 0 < τ) {X : Vec (d + n)} (hX : splitCoords d n X ∈ box d n (τ / 128))
    (hSupport : X ∈ (weight M).support)
    (hOff : X ∉ densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))) :
    X ∈ regularSet (k + n) (weight M).support := by
  obtain ⟨y, hy, _, _, hρ, hρτ, hAx, hRad⟩ := h.exists_nearestStratumPoint_of_mem_small_box hτ hX hOff
  let ρ := dist X ((splitCoords d n).symm (Φ y, y))
  let align := fun (x : Vec d × Vec n) => inverseSpineRotation (fderiv ℝ Φ y) (x - (Φ y, y))
  let a := align (splitCoords d n X)
  change 0 < ρ at hρ
  change ρ < τ / 16 at hρτ
  have hSolid : a ∈ annularSolid ρ := by
    change ρ / 2 < ‖a.1‖ ∧ ‖a.1‖ < 2 * ρ ∧ ‖a.2‖ < 2 * ρ
    change a.2 = 0 at hAx
    change ‖a.1‖ = ρ at hRad
    rw [hRad, hAx, norm_zero]
    exact ⟨by linarith only [hρ], by linarith only [hρ], by linarith only [hρ]⟩
  obtain ⟨W, w, hw⟩ := h.annular.exists_rescaledSimonAnnulus hy hρ hρτ
  have hSource : a ∈ align '' (splitCoords d n '' (weight M).support) :=
    ⟨splitCoords d n X, ⟨X, hSupport, rfl⟩, rfl⟩
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hEq⟩ := hw.reg ⟨hSource, hSolid⟩
  have hDisp := congrArg (spineRotation (fderiv ℝ Φ y)) hEq
  change spineRotation (fderiv ℝ Φ y) (inverseSpineRotation (fderiv ℝ Φ y)
      (splitCoords d n Z - (Φ y, y))) =
    spineRotation (fderiv ℝ Φ y) (inverseSpineRotation (fderiv ℝ Φ y)
      (splitCoords d n X - (Φ y, y))) at hDisp
  simp only [spineRotation_inverseSpineRotation, sub_left_inj] at hDisp
  exact ((splitCoords d n).injective hDisp) ▸ hZ

end Schauder.Analyticity
