import Schauder.Estimates.Superlinear.Interior.SuperlinearBaseChart
import Schauder.Estimates.Superlinear.Spine.SuperlinearZeroTraceEstimate

/-! The zero-trace spectral estimate in the coordinates and metric of the statement. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {n : ℕ}

theorem mem_superlinearUnitCylinder_iff (x : SpineBase n) :
    x ∈ superlinearUnitCylinder (spineBaseRadial n) ↔ spineBaseChart n x ∈ cylinder n 1 := by
  rw [superlinearUnitCylinder, mem_setOf_eq, cylinder, mem_prod, mem_Ioo, mem_ball, dist_zero_right,
    superlinearTentHeight, norm_spineBase_tangent, superlinearRadius_spineBase]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨⟨h₀, h₁⟩, by nlinarith [norm_nonneg (spineBaseChart n x).2]⟩
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    exact ⟨h₀, h₁, by nlinarith [norm_nonneg (spineBaseChart n x).2]⟩

theorem mem_superlinearHalfCylinder_iff (x : SpineBase n) :
    x ∈ superlinearHalfCylinder (spineBaseRadial n) ↔ spineBaseChart n x ∈ cylinder n (1 / 2) := by
  rw [superlinearHalfCylinder, mem_setOf_eq, cylinder, mem_prod, mem_Ioo, mem_ball, dist_zero_right,
    norm_spineBase_tangent, superlinearRadius_spineBase]
  exact and_assoc.symm

/-- A coordinate jet term transported along the Hilbert product chart. -/
def SuperlinearResolventTerm.pullbackSpineBase :
    SuperlinearResolventTerm (Point n) → SuperlinearResolventTerm (SpineBase n)
  | .value => .value
  | .angular => .angular
  | .deriv v => .deriv ((spineBaseChart n).symm v)
  | .angularDeriv v => .angularDeriv ((spineBaseChart n).symm v)
  | .second v w => .second ((spineBaseChart n).symm v) ((spineBaseChart n).symm w)

/-- The weighted coordinate expressions in the original half-cylinder. -/
def superlinearPointSpectralTerm (term : SuperlinearResolventTerm (Point n)) (eigen : ℕ → ℝ)
    (q : Point n → CountableAngularModes) (p : Point n) (i : ℕ) : ℂ :=
  match term with
  | .value => q p i
  | .angular => (eigen i : ℂ) * q p i
  | .deriv v => (p.1 : ℂ) * dirDeriv v q p i
  | .angularDeriv v => (p.1 : ℂ) * ((√(eigen i) : ℝ) : ℂ) * dirDeriv v q p i
  | .second v w => ((p.1 ^ 2 : ℝ) : ℂ) * dirDeriv v (dirDeriv w q) p i

theorem superlinearWeightedSpectralTerm_spineBaseChart (term : SuperlinearResolventTerm (Point n))
    (eigen : ℕ → ℝ) {q : Point n → CountableAngularModes} {x : SpineBase n}
    (hq : ContDiffAt ℝ 2 q (spineBaseChart n x)) (i : ℕ) :
    superlinearWeightedSpectralTerm term.pullbackSpineBase eigen (spineBaseRadial n)
        (q ∘ spineBaseChart n) x i =
      superlinearPointSpectralTerm term eigen q (spineBaseChart n x) i := by
  let A := spineBaseChart n
  have hF (v : SpineBase n) : fderiv ℝ (q ∘ A) x v = dirDeriv (A v) q (A x) := by
    exact congrArg (fun L : SpineBase n →L[ℝ] CountableAngularModes => L v)
      ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp x A.toContinuousLinearMap.hasFDerivAt).fderiv
  have hS (v w : SpineBase n) :
      fderiv ℝ (fun y => fderiv ℝ (q ∘ A) y w) x v =
        dirDeriv (A v) (dirDeriv (A w) q) (A x) := by
    have hd : ContDiffAt ℝ 2 (q ∘ A) x := hq.comp x A.toContinuousLinearMap.contDiff.contDiffAt
    let L := ContinuousLinearMap.apply ℝ CountableAngularModes w
    have hd' := (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hEq : fderiv ℝ (fun y => fderiv ℝ (q ∘ A) y w) x v =
        fderiv ℝ (fderiv ℝ (q ∘ A)) x v w := by
      exact congrArg (fun B : SpineBase n →L[ℝ] CountableAngularModes => B v)
        (L.hasFDerivAt.comp x hd'.hasFDerivAt).fderiv
    exact hEq.trans ((fderiv_fderiv_comp_clm_apply_of_contDiffAt A.toContinuousLinearMap q x v w hq).trans
      (dirDeriv_dirDeriv_eq_secondFDeriv hq (A v) (A w)).symm)
  have ha (v : Point n) : A (A.symm v) = v := A.apply_symm_apply v
  change superlinearWeightedSpectralTerm term.pullbackSpineBase eigen (spineBaseRadial n) (q ∘ A) x i =
    superlinearPointSpectralTerm term eigen q (A x) i
  cases term <;> simp [superlinearWeightedSpectralTerm, SuperlinearResolventTerm.pullbackSpineBase,
    SuperlinearResolventTerm.baseOrder, superlinearSpectralTerm, superlinearPointSpectralTerm,
    superlinearRadius_spineBase, hF, hS, ha, A, mul_assoc]

/-- The zero-trace estimate in the manuscript's joint product metric. -/
theorem exists_superlinear_zero_trace_point_estimate (k n : ℕ) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {γ gap : ℝ} (hαγ : (α : ℝ) < γ)
    (hgap : gap = γ * (γ + k)) {κ : Type*} [Fintype κ]
    (terms : κ → SuperlinearResolventTerm (Point n)) :
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, gap ≤ eigen i) →
      ∀ {q Aq f : Point n → CountableAngularModes} {M Mb : ℝ≥0},
        ContDiffOn ℝ 2 q (cylinder n 1) →
        (∀ p ∈ cylinder n 1, ‖q p‖ ≤ (Mb : ℝ)) →
        (∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ (M : ℝ)) →
        (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (M : ℝ) * p.1 ^ (α : ℝ)) →
        (∀ p ∈ cylinder n 1, ∀ w ∈ cylinder n 1,
          ‖f p - f w‖ ≤ (M : ℝ) * jointDist p w ^ (α : ℝ)) →
        (∀ p ∈ cylinder n 1, ∀ i, Aq p i = (eigen i : ℂ) * q p i) →
        (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p = f p + Aq p) →
        ∀ j, ∃ H : Point n → CountableAngularModes,
          (∀ p ∈ cylinder n (1 / 2), ∀ i, H p i = superlinearPointSpectralTerm (terms j) eigen q p i) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ) * p.1 ^ (α : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ∀ w ∈ cylinder n (1 / 2),
            ‖H p - H w‖ ≤ (↑(C * M) : ℝ) * jointDist p w ^ (α : ℝ)) := by
  let φ : ContDiffBump (0 : SpineBase n) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let A := spineBaseChart n
  let v := spineBaseRadial n
  let U := superlinearUnitCylinder v
  let W := superlinearHalfCylinder v
  let r := superlinearRadius v
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_zero_trace_estimate φ k hα₀ hα₁ hαγ hgap
    (spineBaseBasis n) (.inl ()) (fun j => (terms j).pullbackSpineBase)
  refine ⟨2 * C, ?_⟩
  intro eigen heigen q Aq f M Mb hq hqsize hAnchor hfsize hfhold hAq heq j
  let u := q ∘ A
  let g := f ∘ A
  let Au := Aq ∘ A
  have hmaps : MapsTo A U (cylinder n 1) := fun x hx => (mem_superlinearUnitCylinder_iff x).mp hx
  have hu : ContDiffOn ℝ 2 u U := hq.comp A.toContinuousLinearMap.contDiff.contDiffOn hmaps
  have hU₁ : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hhead (x : SpineBase n) : r x = (A x).1 := superlinearRadius_spineBase x
  have huSize (x : SpineBase n) (hx : x ∈ U) : ‖u x‖ ≤ (Mb : ℝ) := hqsize _ (hmaps hx)
  have huAnchor (x : SpineBase n) (hx : x ∈ U) :
      r x * ‖u x‖ ≤ (↑(2 * M) : ℝ) := by
    rw [hhead]
    exact (hAnchor _ (hmaps hx)).trans (by push_cast; linarith only [M.coe_nonneg])
  have hgSize (x : SpineBase n) (hx : x ∈ U) :
      ‖g x‖ ≤ (↑(2 * M) : ℝ) * r x ^ (α : ℝ) := by
    rw [hhead]
    exact (hfsize _ (hmaps hx)).trans (mul_le_mul_of_nonneg_right
      (by push_cast; linarith only [M.coe_nonneg]) (Real.rpow_nonneg (hmaps hx).1.1.le _))
  have hgHold : HolderOnWith (2 * M) α g U := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm]
    have hα : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    have h2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα
    calc
      _ ≤ (M : ℝ) * jointDist (A x) (A y) ^ (α : ℝ) := hfhold _ (hmaps hx) _ (hmaps hy)
      _ ≤ (M : ℝ) * (2 * dist x y) ^ (α : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by unfold jointDist; positivity) (jointDist_spineBase_le x y) α.coe_nonneg)
        M.coe_nonneg
      _ = (M : ℝ) * ((2 : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) dist_nonneg]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ))
        push_cast
        exact (mul_le_mul_of_nonneg_left h M.coe_nonneg).trans_eq (by ring)
  have hgraph (x : SpineBase n) (hx : x ∈ U) (i : ℕ) : Au x i = (eigen i : ℂ) * u x i :=
    hAq _ (hmaps hx) i
  have huEq (x : SpineBase n) (hx : x ∈ U) :
      r x ^ 2 • Δ u x + fderiv ℝ u x ((((k : ℝ) + 1) * r x) • v) = g x + Au x :=
    (normalizedSuperlinearBase_spineBaseChart k q x (hq.contDiffAt (hU₁.mem_nhds (hmaps hx)))).trans
      (heq _ (hmaps hx))
  obtain ⟨H, hH, hsize, hhold⟩ :=
    hC eigen heigen hu huSize huAnchor hgSize hgHold hgraph huEq j
  have hW (p : Point n) (hp : p ∈ cylinder n (1 / 2)) : A.symm p ∈ W :=
    (mem_superlinearHalfCylinder_iff _).mpr (by simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hp)
  have hsub : cylinder n (1 / 2) ⊆ cylinder n 1 := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, ball_subset_ball (by norm_num) hp.2⟩
  have hcoeff : C * (2 * M) = (2 * C) * M := by ring
  refine ⟨H ∘ A.symm, ?_, ?_, ?_⟩
  · intro p hp i
    have h := (hH (A.symm p) (hW p hp) i).trans (superlinearWeightedSpectralTerm_spineBaseChart
      (terms j) eigen (x := A.symm p)
      (hq.contDiffAt (hU₁.mem_nhds (by simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hsub hp))) i)
    simpa only [A, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using h
  · intro p hp
    have ht : r (A.symm p) = p.1 := by rw [hhead, A.apply_symm_apply]
    have hs := hsize (A.symm p) (hW p hp)
    change ‖H (A.symm p)‖ ≤ (↑(C * (2 * M)) : ℝ) * r (A.symm p) ^ (α : ℝ) at hs
    rw [hcoeff, ht] at hs
    exact hs
  · intro p hp w hw
    have h := hhold.dist_le (hW p hp) (hW w hw)
    rw [dist_eq_norm, hcoeff] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (by simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using spineBase_dist_le_jointDist (A.symm p) (A.symm w))
      α.coe_nonneg) (by positivity))

end

end Schauder
