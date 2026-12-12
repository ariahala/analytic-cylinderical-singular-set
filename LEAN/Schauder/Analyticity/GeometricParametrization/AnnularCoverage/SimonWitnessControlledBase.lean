import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessRescaledGraph
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalParametrization

/-! # Controlled base parameters for a small aligned annular graph -/

namespace Schauder.Analyticity

open Set
open scoped InnerProductSpace

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {Θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
variable {W : Set (ℝ × Γ × Vec n)} {w : ℝ × Γ × Vec n → Vec d}

/-- The radial coordinate lies between the transverse graph norm minus
the height and the transverse graph norm, after undoing dilation. -/
theorem RescaledSimonAnnulus.radial_bounds_of_scaledGraph_norm
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ θ, ‖Θ θ‖ = 1) {p : ℝ × Γ × Vec n} (hp : p ∈ W) :
    ‖(ρ • rescaledSimonGraph Θ w p).1‖ / ρ - ‖w p‖ ≤ p.1 ∧
      p.1 ≤ ‖(ρ • rescaledSimonGraph Θ w p).1‖ / ρ := by
  let v := p.1 • Θ p.2.1 + w p
  have hNorm : ‖(ρ • rescaledSimonGraph Θ w p).1‖ / ρ = ‖v‖ := by
    change ‖ρ • v‖ / ρ = ‖v‖
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_div_cancel_left₀ _ hρ.ne']
  have hPos := hw.radial_pos p hp
  have hTriangle : ‖v‖ ≤ p.1 + ‖w p‖ := by
    simpa only [v, norm_smul, Real.norm_of_nonneg hPos.le, hΘ, mul_one] using
      norm_add_le (p.1 • Θ p.2.1) (w p)
  have hOrth : ⟪Θ p.2.1, w p⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_insert _ _)) (hw.normal p hp)
  have hInner : ⟪Θ p.2.1, v⟫_ℝ = p.1 := by
    simp only [v, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hΘ, one_pow, mul_one, hOrth, add_zero]
  rw [hNorm]
  refine ⟨sub_le_iff_le_add.mpr hTriangle, ?_⟩
  simpa only [hInner, abs_of_pos hPos, hΘ, one_mul] using abs_real_inner_le_norm (Θ p.2.1) v

/-- Small height and normality place the base parameter of a graph point
in the controlled region whenever its image lies in the aligned solid. -/
theorem RescaledSimonAnnulus.mem_controlledRegion_of_graph_mem_annularSolid
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ θ, ‖Θ θ‖ = 1) {p : ℝ × Γ × Vec n} (hp : p ∈ W)
    (hHeight : ‖w p‖ ≤ 1 / 8) (hSolid : ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ) :
    p ∈ witnessParameterRegion Γ n 3 := by
  let v := (ρ • rescaledSimonGraph Θ w p).1
  change ρ / 2 < ‖v‖ ∧ ‖v‖ < 2 * ρ ∧ ‖ρ • p.2.2‖ < 2 * ρ at hSolid
  have hLower : (1 / 2 : ℝ) < ‖v‖ / ρ := (lt_div_iff₀ hρ).mpr (by linarith only [hSolid.1])
  have hUpper : ‖v‖ / ρ < 2 := (div_lt_iff₀ hρ).mpr hSolid.2.1
  have hAxial : ‖p.2.2‖ < 2 := by
    have h := hSolid.2.2
    rw [norm_smul, Real.norm_of_nonneg hρ.le] at h
    by_contra hNot
    have hNonneg := mul_nonneg hρ.le (sub_nonneg.mpr (le_of_not_gt hNot))
    nlinarith only [h, hNonneg]
  obtain ⟨hRadialLower, hRadialUpper⟩ := hw.radial_bounds_of_scaledGraph_norm hρ hΘ hp
  change ‖v‖ / ρ - ‖w p‖ ≤ p.1 at hRadialLower
  change p.1 ≤ ‖v‖ / ρ at hRadialUpper
  exact ⟨⟨by linarith only [hLower, hRadialLower, hHeight], by linarith only [hUpper, hRadialUpper]⟩,
    by linarith only [hAxial]⟩

/-- A height bound on the same aligned graph at the preimages of the solid
localizes the reverse support inclusion to the controlled parameter region. -/
theorem RescaledSimonAnnulus.support_inter_subset_image_controlled_of_height_bound
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ θ, ‖Θ θ‖ = 1)
    (hHeight : ∀ p ∈ W, ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ → ‖w p‖ ≤ 1 / 8) :
    S ∩ annularSolid ρ ⊆
      (fun p => ρ • rescaledSimonGraph Θ w p) '' witnessParameterRegion Γ n 3 := by
  intro X hX
  rw [← hw.image_inter] at hX
  obtain ⟨⟨p, hp, rfl⟩, hSolid⟩ := hX
  exact ⟨p, hw.mem_controlledRegion_of_graph_mem_annularSolid hρ hΘ hp (hHeight p hp hSolid) hSolid, rfl⟩

end Schauder.Analyticity
