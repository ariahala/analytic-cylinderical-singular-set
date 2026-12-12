import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraightening

/-! # Regularity of the straightened angular parametrization -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

private def normalizedAction (e : Vec d ≃L[ℝ] Vec d) (x : Vec d) : Vec d :=
  NormedSpace.normalize (e x)

private theorem normalizedAction_normalize (e : Vec d ≃L[ℝ] Vec d) {x : Vec d} (hx : x ≠ 0) :
    normalizedAction e (NormedSpace.normalize x) = normalizedAction e x := by
  change NormedSpace.normalize (e (‖x‖⁻¹ • x)) = NormedSpace.normalize (e x)
  rw [map_smul, NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]

private theorem contDiffAt_normalizedAction (e : Vec d ≃L[ℝ] Vec d) {x : Vec d} (hx : x ≠ 0) (m : ℕ) :
    ContDiffAt ℝ m (normalizedAction e) x := by
  have he : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
  have hnorm := (contDiffAt_norm (n := (m : WithTop ℕ∞)) ℝ he).comp x e.contDiff.contDiffAt
  exact (hnorm.inv (norm_ne_zero_iff.mpr he)).smul e.contDiff.contDiffAt

/-- For every tilt, straightening preserves the embedding, smooth chart
parametrizations and injective chart differentials of the normalized horizontal link. -/
theorem straightenedHorizontalDirection_regularEmbedding (A : LinkAtlas l Γ) (L : Vec n →L[ℝ] Vec d)
    (Ξ : Γ → Vec d) (hΞ : ∀ θ, Ξ θ ≠ 0)
    (he : Topology.IsEmbedding (fun θ => NormedSpace.normalize (Ξ θ)))
    (hs : ∀ i m, ContDiffOn ℝ (m : ℕ) (fun q => NormedSpace.normalize (Ξ (A.param i q))) (A.param i).source)
    (hr : ∀ i p, p ∈ (A.param i).source →
      Function.Injective (fderiv ℝ (fun q => NormedSpace.normalize (Ξ (A.param i q))) p)) :
    Topology.IsEmbedding (straightenedHorizontalDirection L Ξ) ∧
    (∀ i m, ContDiffOn ℝ (m : ℕ) (fun q => straightenedHorizontalDirection L Ξ (A.param i q))
      (A.param i).source) ∧ ∀ i p, p ∈ (A.param i).source →
      Function.Injective (fderiv ℝ (fun q => straightenedHorizontalDirection L Ξ (A.param i q)) p) := by
  let T := horizontalStraighteningMap L
  have hinj := horizontalStraighteningMap_injective L
  let e := (LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  let φ (θ : Γ) := NormedSpace.normalize (Ξ θ)
  let ψ := straightenedHorizontalDirection L Ξ
  have hφ (θ : Γ) : φ θ ≠ 0 := (NormedSpace.normalize_eq_zero_iff _).not.mpr (hΞ θ)
  have hT (θ : Γ) : e (Ξ θ) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (hΞ θ)
  have hψ (θ : Γ) : ψ θ ≠ 0 := (NormedSpace.normalize_eq_zero_iff _).not.mpr (hT θ)
  have forward (θ : Γ) : normalizedAction e (φ θ) = ψ θ :=
    normalizedAction_normalize e (hΞ θ)
  have back (θ : Γ) : normalizedAction e.symm (ψ θ) = φ θ := by
    change normalizedAction e.symm (NormedSpace.normalize (e (Ξ θ))) = _
    rw [normalizedAction_normalize e.symm (hT θ)]
    exact congrArg NormedSpace.normalize (e.symm_apply_apply (Ξ θ))
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr fun θ => by
    have h := (contDiffAt_normalizedAction e (hφ θ) 1).continuousAt.comp he.continuous.continuousAt
    simpa only [Function.comp_def, forward] using h
  have hsm (i : Fin A.count) (m : ℕ) :
      ContDiffOn ℝ m (fun q => ψ (A.param i q)) (A.param i).source := by
    intro q hq
    have hφq : ContDiffWithinAt ℝ m (fun p => φ (A.param i p)) (A.param i).source q := hs i m q hq
    have h := (contDiffAt_normalizedAction e (hφ (A.param i q)) m).comp_contDiffWithinAt q hφq
    simpa only [Function.comp_def, forward] using h
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  refine ⟨(hcont.isClosedEmbedding (fun θ ζ h => he.injective ((back θ).symm.trans
    ((congrArg (normalizedAction e.symm) h).trans (back ζ))))).isEmbedding, hsm, ?_⟩
  intro i p hp
  let f (q : Vec l) := ψ (A.param i q)
  have hf : DifferentiableAt ℝ f p :=
    ((hsm i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hback : (fun q => φ (A.param i q)) = normalizedAction e.symm ∘ f :=
    funext fun q => (back (A.param i q)).symm
  have hid := fderiv_comp p ((contDiffAt_normalizedAction e.symm (hψ (A.param i p)) 1).differentiableAt
    one_ne_zero) hf
  intro x y hxy
  apply hr i p hp
  change fderiv ℝ (fun q => φ (A.param i q)) p x = fderiv ℝ (fun q => φ (A.param i q)) p y
  rw [hback, hid]
  exact congrArg (fderiv ℝ (normalizedAction e.symm) (f p)) hxy

end

end Schauder.Analyticity
