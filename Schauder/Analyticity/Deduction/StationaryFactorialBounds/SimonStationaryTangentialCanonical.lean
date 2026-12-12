import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialBlockNorm
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrial

/-! # Coherent angular witnesses for nested-cylinder differences -/

namespace Schauder.Analyticity
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {R S : ℝ}

private theorem blocks_eq_values {hs : 2 ≤ s} {z q : Point n → LinkSobolev A s} {p : Point n}
    {U U' : LinkTensorSobolev A 1 s} {M M' : PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H H' : LinkTensorSobolev A 2 s}
    (h : has_cone_angular_blocks A hs z q p U M H) (h' : has_cone_angular_blocks A hs z q p U' M' H') :
    stationaryTensorRep A 1 s U = stationaryTensorRep A 1 s U' ∧
    (∀ j, stationaryTensorRep A 1 s (M j) = stationaryTensorRep A 1 s (M' j)) ∧
    stationaryTensorRep A 2 s H = stationaryTensorRep A 2 s H' := by
  refine ⟨?_,fun j => ?_,?_⟩ <;> apply stationaryTensorRep_eq <;>
    apply (stationaryTensorCellValues_eq_iff A _ _).2 <;> intro i <;>
    filter_upwards [h i,h' i] with u hu hv <;> intro hx a
  · exact ((hu hx).1 a).trans ((hv hx).1 a).symm
  · exact ((hu hx).2.1 j a).trans ((hv hx).2.1 j a).symm
  · exact ((hu hx).2.2 a).trans ((hv hx).2.2 a).symm

theorem has_cone_angular_blocks_stationaryTensorRep {hs : 2 ≤ s} {z q : Point n → LinkSobolev A s}
    {p : Point n} {U : LinkTensorSobolev A 1 s} {M : PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H : LinkTensorSobolev A 2 s} (h : has_cone_angular_blocks A hs z q p U M H) :
    has_cone_angular_blocks A hs z q p (stationaryTensorRep A 1 s U)
      (WithLp.toLp 2 fun j => stationaryTensorRep A 1 s (M j)) (stationaryTensorRep A 2 s H) := by
  intro i
  have eqv {b} (T : LinkTensorSobolev A b s) :=
    (stationaryTensorCellValues_eq_iff A _ _).1 (stationaryTensorRep_values A T) i
  filter_upwards [h i,eqv U,eqv H,ae_all_iff.mpr fun j => eqv (M j)] with u hval hU hH hM
  intro hx
  exact ⟨fun a => (hU hx a).trans ((hval hx).1 a),
    fun j a => (hM j hx a).trans ((hval hx).2.1 j a),fun a => (hH hx a).trans ((hval hx).2.2 a)⟩

/-- Fix angular representatives in a way compatible with all cylinder restrictions
and tangential differences of a trial. -/
def SimonWeakTranslationTrial.canonicalAngular (T : SimonWeakTranslationTrial A k n s R) :
    SimonWeakTranslationTrial A k n s R :=
  { T with
    angularGradient := fun p => stationaryTensorRep A 1 s (T.angularGradient p)
    mixedHessian := fun p => WithLp.toLp 2 fun j => stationaryTensorRep A 1 s (T.mixedHessian p j)
    angularHessian := fun p => stationaryTensorRep A 2 s (T.angularHessian p)
    blocks := fun hs p hp => has_cone_angular_blocks_stationaryTensorRep (T.blocks hs p hp) }

theorem SimonWeakTranslationTrial.mixedSeminorm_canonicalAngular_le (T : SimonWeakTranslationTrial A k n s R)
    (α : ℝ≥0) : T.canonicalAngular.mixedSeminorm α ≤ T.mixedSeminorm α :=
  cylMinimalXOn_stationaryTensorRep_le A k α R T.height T.center T.label T.angularGradient
    T.mixedHessian T.angularHessian

/-- The angular witnesses have been chosen by projection of their cell values. -/
def SimonWeakTranslationTrial.HasCanonicalAngular (T : SimonWeakTranslationTrial A k n s R) : Prop :=
  ∀ p ∈ cylinder n R,
    stationaryTensorRep A 1 s (T.angularGradient p) = T.angularGradient p ∧
    (∀ j, stationaryTensorRep A 1 s (T.mixedHessian p j) = T.mixedHessian p j) ∧
    stationaryTensorRep A 2 s (T.angularHessian p) = T.angularHessian p

theorem SimonWeakTranslationTrial.hasCanonicalAngular_canonicalAngular (T : SimonWeakTranslationTrial A k n s R) :
    T.canonicalAngular.HasCanonicalAngular :=
  fun _ _ => ⟨stationaryTensorRep_idem _ _,fun _ => stationaryTensorRep_idem _ _,stationaryTensorRep_idem _ _⟩

open private SimonWeakTranslationTrial.shift_maps SimonWeakTranslationTrial.cylinder_subset from Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrial

theorem SimonWeakTranslationTrial.HasCanonicalAngular.diffQuotTrial {T : SimonWeakTranslationTrial A k n s S}
    (h : T.HasCanonicalAngular) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (t : ℝ) (v : Vec n)
    (hfit : ‖t • v‖ + R ≤ S) : (T.diffQuotTrial hs t v hfit).HasCanonicalAngular := by
  intro p hp
  have h₀ := h p (SimonWeakTranslationTrial.cylinder_subset ((le_add_of_nonneg_left (norm_nonneg _)).trans hfit) hp)
  have h₁ := h _ (SimonWeakTranslationTrial.shift_maps (t • v) hfit hp)
  change stationaryTensorRep A 1 s _ = _ ∧ (∀ j, stationaryTensorRep A 1 s _ = _) ∧ stationaryTensorRep A 2 s _ = _
  refine ⟨?_, fun j => ?_, ?_⟩
  · change stationaryTensorRep A 1 s (t⁻¹ • (_ - _)) = _
    rw [map_smul,map_sub,h₀.1,h₁.1]
    rfl
  · change stationaryTensorRep A 1 s (t⁻¹ • (T.mixedHessian (spineRescale (t • v) 1 p) j - T.mixedHessian p j)) =
      t⁻¹ • (T.mixedHessian (spineRescale (t • v) 1 p) j - T.mixedHessian p j)
    rw [map_smul,map_sub,h₀.2.1 j,h₁.2.1 j]
  · change stationaryTensorRep A 2 s (t⁻¹ • (_ - _)) = _
    rw [map_smul,map_sub,h₀.2.2,h₁.2.2]
    rfl

/-- Any angular witnesses produced by the localization estimate bound the
fixed mixed norm of the same weak trial. -/
theorem SimonWeakTranslationTrial.HasCanonicalAngular.mixedSeminorm_le_of_blocks
    {T : SimonWeakTranslationTrial A k n s R} (hc : T.HasCanonicalAngular) (hs : 2 ≤ s) (α : ℝ≥0)
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (h : ∀ p ∈ cylinder n R, has_cone_angular_blocks A hs T.height T.divided p (U p) (M p) (H p)) :
    T.mixedSeminorm α ≤ cylMinimalXOn A k α 1 (cylinder n R) T.height T.center T.label U M H := by
  apply le_trans _ (cylMinimalXOn_stationaryTensorRep_le A k α R T.height T.center T.label U M H)
  apply le_of_eq
  unfold SimonWeakTranslationTrial.mixedSeminorm cylMinimalXOn
  simp only [cylScaledHolderOn_one_cylinder]
  have he p (hp : p ∈ cylinder n R) := blocks_eq_values (T.blocks hs p hp) (h p hp)
  have hU p (hp : p ∈ cylinder n R) := (hc p hp).1.symm.trans (he p hp).1
  have hM p (hp : p ∈ cylinder n R) :
      T.mixedHessian p = WithLp.toLp 2 (fun j => stationaryTensorRep A 1 s (M p j)) :=
    PiLp.ext fun j => ((hc p hp).2.1 j).symm.trans ((he p hp).2.1 j)
  have hH p (hp : p ∈ cylinder n R) := (hc p hp).2.2.symm.trans (he p hp).2.2
  have e₁ := cylHolder_congr α R (u := fun p => WithLp.toLp 2 (cylGradient T.height p, T.angularGradient p))
    (v := fun p => WithLp.toLp 2 (cylGradient T.height p, stationaryTensorRep A 1 s (U p)))
    (fun p hp => by dsimp only; rw [hU p hp])
  have e₂ := cylHolder_congr α R (u := fun p => WithLp.toLp 2 (weightedHessian T.height p,
      WithLp.toLp 2 (T.mixedHessian p, WithLp.toLp 2 (T.mixedHessian p,T.angularHessian p))))
    (v := fun p => WithLp.toLp 2 (weightedHessian T.height p,
      WithLp.toLp 2 (WithLp.toLp 2 (fun j => stationaryTensorRep A 1 s (M p j)),
        WithLp.toLp 2 (WithLp.toLp 2 (fun j => stationaryTensorRep A 1 s (M p j)),stationaryTensorRep A 2 s (H p)))))
    (fun p hp => by dsimp only; rw [hM p hp,hH p hp])
  rw [e₁,e₂]

end
end Schauder.Analyticity
