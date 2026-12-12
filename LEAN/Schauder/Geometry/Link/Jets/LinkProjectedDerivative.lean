import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Differential identities for the orthogonal normal projection. -/

namespace Schauder

open scoped InnerProductSpace

noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_apply_fixed {P : X → E →L[ℝ] E} {x : X}
    (hP : DifferentiableAt ℝ P x) (a : E) (v : X) :
    fderiv ℝ (fun y => P y a) x v = fderiv ℝ P x v a :=
  congrArg (fun L : X →L[ℝ] E => L v) ((ContinuousLinearMap.apply ℝ E a).fderiv_comp_left hP)

/-- Differentiating a family of symmetric maps preserves symmetry. -/
theorem inner_fderiv_projection_symm {P : X → E →L[ℝ] E} {x : X}
    (hP : DifferentiableAt ℝ P x)
    (hSymm : ∀ y a b, ⟪P y a, b⟫_ℝ = ⟪a, P y b⟫_ℝ)
    (v : X) (a b : E) :
    ⟪fderiv ℝ P x v a, b⟫_ℝ = ⟪a, fderiv ℝ P x v b⟫_ℝ := by
  have hderiv (u w : E) :
      fderiv ℝ (fun y => ⟪u, P y w⟫_ℝ) x v = ⟪u, fderiv ℝ P x v w⟫_ℝ := by
    let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E w)
    exact congrArg (fun T : X →L[ℝ] ℝ => T v) (L.fderiv_comp_left hP)
  have hfun : (fun y => ⟪b, P y a⟫_ℝ) = fun y => ⟪a, P y b⟫_ℝ := by
    funext y
    exact (real_inner_comm _ _).trans (hSymm y a b)
  calc
    _ = fderiv ℝ (fun y => ⟪b, P y a⟫_ℝ) x v := by rw [hderiv, real_inner_comm]
    _ = _ := by rw [hfun, hderiv]

/-- The derivative of a projection sends a vector in its image to its kernel. -/
theorem fderiv_projection_image_to_kernel {P : X → E →L[ℝ] E} {x : X}
    (hP : DifferentiableAt ℝ P x) (hP₂ : ∀ y a, P y (P y a) = P y a)
    (v : X) {a : E} (ha : P x a = a) :
    P x (fderiv ℝ P x v a) = 0 := by
  have hd : DifferentiableAt ℝ (fun y => P y a) x :=
    (ContinuousLinearMap.apply ℝ E a).differentiableAt.comp x hP
  have h := congrArg (fun D : X →L[ℝ] E => D v) (fderiv_clm_apply hP hd)
  have hfun : (fun y => P y (P y a)) = fun y => P y a := funext fun y => hP₂ y a
  change fderiv ℝ (fun y => P y (P y a)) x v =
    P x (fderiv ℝ (fun y => P y a) x v) + fderiv ℝ P x v (P x a) at h
  rw [hfun, ha, fderiv_apply_fixed hP a v] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- A smooth section of the image has its transverse derivative given by
differentiation of the projection itself. -/
theorem fderiv_fixed_projection {P : X → E →L[ℝ] E} {u : X → E} {x : X}
    (hP : DifferentiableAt ℝ P x) (hu : DifferentiableAt ℝ u x)
    (hFix : ∀ y, P y (u y) = u y) (v : X) :
    fderiv ℝ u x v = fderiv ℝ P x v (u x) + P x (fderiv ℝ u x v) := by
  have h := congrArg (fun D : X →L[ℝ] E => D v) (fderiv_clm_apply hP hu)
  change fderiv ℝ (fun y => P y (u y)) x v =
    P x (fderiv ℝ u x v) + fderiv ℝ P x v (u x) at h
  rw [funext hFix] at h
  exact h.trans (add_comm _ _)

/-- The term produced by differentiating the projection in a projected
second derivative is the inner product of the two transverse derivatives. -/
theorem inner_projection_fderiv_fderiv_eq {P : X → E →L[ℝ] E} {u : X → E} {x : X}
    (hP : DifferentiableAt ℝ P x) (hu : DifferentiableAt ℝ u x)
    (hSymm : ∀ y a b, ⟪P y a, b⟫_ℝ = ⟪a, P y b⟫_ℝ)
    (hP₂ : ∀ y a, P y (P y a) = P y a) (hFix : ∀ y, P y (u y) = u y)
    (v w : X) {b : E} (hb : P x b = b) :
    ⟪P x (fderiv ℝ P x v (fderiv ℝ u x w)), b⟫_ℝ =
      ⟪fderiv ℝ P x w (u x), fderiv ℝ P x v b⟫_ℝ := by
  calc
    _ = ⟪fderiv ℝ P x v (fderiv ℝ u x w), b⟫_ℝ := by rw [hSymm, hb]
    _ = ⟪fderiv ℝ u x w, fderiv ℝ P x v b⟫_ℝ := inner_fderiv_projection_symm hP hSymm v _ _
    _ = _ := by
      conv_lhs => rw [fderiv_fixed_projection hP hu hFix w]
      rw [inner_add_left, hSymm, fderiv_projection_image_to_kernel hP hP₂ v hb,
        inner_zero_right, add_zero]

end

end Schauder
