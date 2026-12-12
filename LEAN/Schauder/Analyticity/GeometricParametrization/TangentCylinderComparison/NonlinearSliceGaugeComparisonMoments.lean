import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularLift
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets

/-! # Higher Hölder comparison of the two annular gauge moments -/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped BigOperators ContDiff

noncomputable section

variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

private theorem horizontalHolderBound_continuousMap_of_pointwise {S : Set E}
    {f : E → C(K, F)} {g : E → K → F} {m : ℕ} {γ B : ℝ} (hB : 0 ≤ B)
    (heval : ∀ j ≤ m, ∀ x ∈ S, ∀ (v : Fin j → E) (θ : K),
      iteratedFDeriv ℝ j f x v θ = iteratedFDeriv ℝ j (fun y => g y θ) x v)
    (hjet : ∀ j ≤ m, ∀ x ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B)
    (hHolder : ∀ x ∈ S, ∀ y ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ m (fun z => g z θ) x -
        iteratedFDeriv ℝ m (fun z => g z θ) y‖ ≤ B * dist x y ^ γ) :
    HorizontalHolderBound S f m γ B := by
  refine ⟨fun j hj x hx => norm_iteratedFDeriv_continuousMap_le hB
    (heval j hj x hx) (hjet j hj x hx), ?_⟩
  intro x hx y hy
  apply norm_multilinearContinuousMap_le (mul_nonneg hB (Real.rpow_nonneg dist_nonneg _))
  intro v θ
  change ‖iteratedFDeriv ℝ m f x v θ - iteratedFDeriv ℝ m f y v θ‖ ≤ _
  rw [heval m le_rfl x hx v θ, heval m le_rfl y hy v θ]
  let D := iteratedFDeriv ℝ m (fun z => g z θ) x - iteratedFDeriv ℝ m (fun z => g z θ) y
  exact (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hHolder x hx y hy θ)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private theorem HorizontalHolderBound.comp_left_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {f : E → X} {m : ℕ} {γ B C : ℝ} (h : HorizontalHolderBound S f m γ B)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ C) :
    HorizontalHolderBound S (L ∘ f) m γ (C * B) := by
  have hC : 0 ≤ C := (norm_nonneg L).trans hL
  have hproj {j : ℕ} (A : E [×j]→L[ℝ] X) :
      ‖L.compContinuousMultilinearMap A‖ ≤ C * ‖A‖ :=
    (L.norm_compContinuousMultilinearMap_le A).trans
      (mul_le_mul_of_nonneg_right hL A.opNorm_nonneg)
  refine ⟨fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · rw [L.iteratedFDeriv_comp_left (hf x hx) (by simp)]
    exact (hproj _).trans (mul_le_mul_of_nonneg_left (h.1 j hj x hx) hC)
  · rw [L.iteratedFDeriv_comp_left (hf x hx) (by simp),
      L.iteratedFDeriv_comp_left (hf y hy) (by simp)]
    have he :
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) -
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f y) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y) := by
      ext v
      exact (map_sub L _ _).symm
    rw [he, mul_assoc]
    exact (hproj _).trans (mul_le_mul_of_nonneg_left (h.2 x hx y hy) hC)

variable {l d : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

private theorem norm_unitAnnulusGaugeMoments_comp_linkContinuousJetL_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    ‖(unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)‖ ≤
      ‖linkContinuousJetL A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (linkContinuousJetL A))
  intro f
  exact (norm_unitAnnulusGaugeMoments_le A hsphere k (linkContinuousJetL A f)).trans
    ((linkContinuousJetL A).le_opNorm f)

/-- Uniform pointwise jet and Hölder bounds on a signed angular displacement
difference transfer to its two projected moments. Since the projections and
jet realization are linear, these are the differences of the endpoint moments. -/
theorem exists_unitAnnulusGaugeMoments_holderBound_of_pointwise
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {S : Set E} (hS : IsOpen S) (g : E → Γ → Vec d) (m : ℕ) {γ B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ ∞ (fun y => g y θ) x)
    (hcont : ∀ j : ℕ, ContinuousOn
      (fun z : E × Γ => iteratedFDeriv ℝ j (fun y => g y z.2) z.1) (S ×ˢ univ))
    (hjet : ∀ j ≤ m, ∀ x ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B)
    (hHolder : ∀ x ∈ S, ∀ y ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ m (fun z => g z θ) x -
        iteratedFDeriv ℝ m (fun z => g z θ) y‖ ≤ B * dist x y ^ γ) :
    ∃ f : E → C(Γ, Vec d), ContDiffOn ℝ ∞ f S ∧
      (∀ x ∈ S, ∀ θ, f x θ = g x θ) ∧
      HorizontalHolderBound S (fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f x)))
        m γ (‖linkContinuousJetL A‖ * B) := by
  obtain ⟨f, hf, heq, heval⟩ := exists_contDiffOn_continuousMap_of_pointwise_jets hS g hg hcont
  have hb : HorizontalHolderBound S f m γ B :=
    horizontalHolderBound_continuousMap_of_pointwise hB (fun j _ => heval j) hjet hHolder
  exact ⟨f, hf, heq,
    hb.comp_left_le (fun _ hx => hf.contDiffAt (hS.mem_nhds hx))
      ((unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A))
      (norm_unitAnnulusGaugeMoments_comp_linkContinuousJetL_le A hsphere k)⟩

/-- Each projected moment jet is bounded by the pointwise norm of the
corresponding angular jet, with the fixed jet-realization factor. -/
theorem exists_unitAnnulusGaugeMoments_jetBound_of_pointwise
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {S : Set E} (hS : IsOpen S) (g : E → Γ → Vec d) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ ∞ (fun y => g y θ) x)
    (hcont : ∀ j : ℕ, ContinuousOn
      (fun z : E × Γ => iteratedFDeriv ℝ j (fun y => g y z.2) z.1) (S ×ˢ univ))
    (hjet : ∀ j ≤ m, ∀ x ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B) :
    ∃ f : E → C(Γ, Vec d), ContDiffOn ℝ ∞ f S ∧
      (∀ x ∈ S, ∀ θ, f x θ = g x θ) ∧
      ∀ j ≤ m, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ j
          (fun y => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f y))) x‖ ≤
          ‖linkContinuousJetL A‖ * B := by
  obtain ⟨f, hf, heq, heval⟩ := exists_contDiffOn_continuousMap_of_pointwise_jets hS g hg hcont
  let L := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  have hL : ‖L‖ ≤ ‖linkContinuousJetL A‖ :=
    norm_unitAnnulusGaugeMoments_comp_linkContinuousJetL_le A hsphere k
  refine ⟨f, hf, heq, ?_⟩
  intro j hj x hx
  have hfj := norm_iteratedFDeriv_continuousMap_le hB (heval j x hx) (hjet j hj x hx)
  calc
    ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ :=
      L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hS.mem_nhds hx)) (by simp)
    _ ≤ ‖linkContinuousJetL A‖ * B :=
      mul_le_mul hL hfj (ContinuousMultilinearMap.opNorm_nonneg _) (norm_nonneg (linkContinuousJetL A))

/-- On a convex open base domain one extra bounded derivative of the angular
displacement difference supplies every spatial Hölder exponent up to one.
The constants of the projected bound depend only on the fixed link jet map. -/
theorem exists_unitAnnulusGaugeMoments_holderBound_of_pointwise_succ
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {S : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (g : E → Γ → Vec d) (m : ℕ)
    {γ B : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hB : 0 ≤ B)
    (hg : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ ∞ (fun y => g y θ) x)
    (hcont : ∀ j : ℕ, ContinuousOn
      (fun z : E × Γ => iteratedFDeriv ℝ j (fun y => g y z.2) z.1) (S ×ˢ univ))
    (hjet : ∀ j ≤ m + 1, ∀ x ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B) :
    ∃ f : E → C(Γ, Vec d), ContDiffOn ℝ ∞ f S ∧
      (∀ x ∈ S, ∀ θ, f x θ = g x θ) ∧
      HorizontalHolderBound S (fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f x)))
        m γ (2 * (‖linkContinuousJetL A‖ * B)) := by
  obtain ⟨f, hf, heq, hfJ⟩ := exists_unitAnnulusGaugeMoments_jetBound_of_pointwise
    A hsphere k hS g (m + 1) hB hg hcont hjet
  let L := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  have hF (x : E) (hx : x ∈ S) : ContDiffAt ℝ ∞ (L ∘ f) x :=
    L.contDiff.contDiffAt.comp x (hf.contDiffAt (hS.mem_nhds hx))
  exact ⟨f, hf, heq,
    horizontalHolderBound_of_succ hSc hF (mul_nonneg (norm_nonneg (linkContinuousJetL A)) hB) hγ hγ₁ hfJ⟩

set_option maxHeartbeats 600000 in
/-- If the two endpoint fields are already realized as continuous angular
sections, the estimate applies to the difference of their actual moments. -/
theorem unitAnnulusGaugeMoments_sub_holderBound_of_pointwise_succ
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {S : Set E} (hS : IsOpen S) (hSc : Convex ℝ S)
    (f₀ f₁ : E → C(Γ, Vec d)) (g : E → Γ → Vec d) (m : ℕ)
    {γ B : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hB : 0 ≤ B)
    (hEq : ∀ x ∈ S, ∀ θ, f₁ x θ - f₀ x θ = g x θ)
    (hg : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ ∞ (fun y => g y θ) x)
    (hcont : ∀ j : ℕ, ContinuousOn
      (fun z : E × Γ => iteratedFDeriv ℝ j (fun y => g y z.2) z.1) (S ×ˢ univ))
    (hjet : ∀ j ≤ m + 1, ∀ x ∈ S, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun y => g y θ) x‖ ≤ B) :
    HorizontalHolderBound S
      ((fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f₁ x))) -
        (fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f₀ x))))
      m γ (2 * (‖linkContinuousJetL A‖ * B)) := by
  obtain ⟨f, _, hf, h⟩ := exists_unitAnnulusGaugeMoments_holderBound_of_pointwise_succ
    A hsphere k hS hSc g m hγ hγ₁ hB hg hcont hjet
  let L := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  let F := L ∘ f
  let G := (L ∘ f₁) - (L ∘ f₀)
  have heq : EqOn F G S := by
    intro x hx
    have hfx : f x = f₁ x - f₀ x := by
      ext1 θ
      change f x θ = f₁ x θ - f₀ x θ
      exact (hf x hx θ).trans (hEq x hx θ).symm
    change L (f x) = L (f₁ x) - L (f₀ x)
    rw [hfx, map_sub]
  have hD (j : ℕ) (x : E) (hx : x ∈ S) :
      iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j G x := by
    simpa only [iteratedFDerivWithin_of_isOpen _ hS hx] using heq.iteratedFDerivWithin j hx
  change HorizontalHolderBound S G m γ _
  refine ⟨fun j hj x hx => hD j x hx ▸ h.1 j hj x hx, ?_⟩
  intro x hx y hy
  rw [← hD m x hx, ← hD m y hy]
  exact h.2 x hx y hy

end

end Schauder.Analyticity
