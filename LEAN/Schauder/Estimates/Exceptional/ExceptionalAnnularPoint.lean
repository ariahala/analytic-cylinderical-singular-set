import Schauder.Estimates.Exceptional.ExceptionalAnnularPatching
import Schauder.Estimates.Superlinear.Spectral.SuperlinearPointSpectralEstimate

/-! The scalar annular estimates in the manuscript's joint product metric. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal

noncomputable section

/-- For an exceptional scalar mode with zero-trace forcing, the pointwise
value bound gives joint Hölder bounds for the value and weighted directional
derivatives on the half cylinder, with radial decay for all three. -/
theorem exists_exceptional_zero_trace_point_jets_of_value_bound (k n : ℕ) (c : ℝ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {q f : Point n → ℝ} {M : ℝ≥0},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∀ p ∈ cylinder n (7 / 8), ‖q p‖ ≤ (M : ℝ) * p.1 ^ (α : ℝ)) →
      (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (M : ℝ) * p.1 ^ (α : ℝ)) →
      (∀ p ∈ cylinder n 1, ∀ w ∈ cylinder n 1,
        ‖f p - f w‖ ≤ (M : ℝ) * jointDist p w ^ (α : ℝ)) →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p + c * q p = f p) →
      let Bound := fun H : Point n → ℝ =>
        (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ) * p.1 ^ (α : ℝ)) ∧
        (∀ p ∈ cylinder n (1 / 2), ∀ w ∈ cylinder n (1 / 2),
          ‖H p - H w‖ ≤ (↑(C * M) : ℝ) * jointDist p w ^ (α : ℝ))
      Bound q ∧ (∀ i, Bound (fun p => p.1 * dirDeriv (coordDir n i) q p)) ∧
        (∀ i j, Bound (fun p => p.1 ^ 2 * dirDeriv (coordDir n i) (dirDeriv (coordDir n j) q) p)) := by
  let φ : ContDiffBump (0 : SpineBase n) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let A := spineBaseChart n
  let e := spineBaseBasis n
  let v := spineBaseRadial n
  let U := superlinearUnitCylinder v
  let W := superlinearHalfCylinder v
  let r := superlinearRadius v
  obtain ⟨C, hC⟩ := exists_exceptional_zero_trace_jets_of_value_bound φ k c hα₀ hα₁ e (.inl ())
  refine ⟨2 * C, ?_⟩
  intro q f M hq hSize hf hHold heq Bound
  let u := q ∘ A
  let g := f ∘ A
  have hmaps : MapsTo A U (cylinder n 1) := fun x hx => (mem_superlinearUnitCylinder_iff x).mp hx
  have hu : ContDiffOn ℝ 2 u U := hq.comp A.toContinuousLinearMap.contDiff.contDiffOn hmaps
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hhead (x : SpineBase n) : r x = (A x).1 := superlinearRadius_spineBase x
  have hW (p : Point n) (hp : p ∈ cylinder n (1 / 2)) : A.symm p ∈ W :=
    (mem_superlinearHalfCylinder_iff _).mpr
      (by simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hp)
  have hsub : cylinder n (1 / 2) ⊆ cylinder n 1 := fun _ hp =>
    ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, ball_subset_ball (by norm_num) hp.2⟩
  have htwo : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (α : ℝ) ≤ 1 by exact_mod_cast hα₁.le)
  have hHold' : HolderOnWith (2 * M) α g U := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm]
    calc
      _ ≤ (M : ℝ) * jointDist (A x) (A y) ^ (α : ℝ) := hHold _ (hmaps hx) _ (hmaps hy)
      _ ≤ (M : ℝ) * (2 * dist x y) ^ (α : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by unfold jointDist; positivity) (jointDist_spineBase_le x y) α.coe_nonneg)
        M.coe_nonneg
      _ = (M : ℝ) * ((2 : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) dist_nonneg]
      _ ≤ _ := by
        push_cast
        rw [mul_comm 2 (M : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg dist_nonneg _)) M.coe_nonneg
  have hdouble (x : SpineBase n) (hx : x ∈ U) :
      (M : ℝ) * r x ^ (α : ℝ) ≤ (↑(2 * M) : ℝ) * r x ^ (α : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left M.coe_nonneg (by norm_num))
      (Real.rpow_nonneg hx.1.le _)
  have hValue (x : SpineBase n) (hx : x ∈ U) (hr : r x < 7 / 8)
      (hy : ‖x - r x • v‖ < 7 / 8) : ‖u x‖ ≤ (↑(2 * M) : ℝ) * r x ^ (α : ℝ) := by
    have hxA : A x ∈ cylinder n (7 / 8) := by
      rw [norm_spineBase_tangent] at hy
      rw [hhead] at hr
      exact ⟨⟨(hmaps hx).1.1, hr⟩, mem_ball_zero_iff.mpr hy⟩
    have h := hSize (A x) hxA
    rw [← hhead x] at h
    exact h.trans (hdouble x hx)
  have hf' (x : SpineBase n) (hx : x ∈ U) : ‖g x‖ ≤ (↑(2 * M) : ℝ) * r x ^ (α : ℝ) := by
    have h := hf (A x) (hmaps hx)
    rw [← hhead x] at h
    exact h.trans (hdouble x hx)
  have heq' (x : SpineBase n) (hx : x ∈ U) :
      superlinearRadialOperator (k : ℝ) v u x + c * u x = g x := by
    have h := normalizedSuperlinearBase_spineBaseChart k q x
      (hq.contDiffAt (hopen.mem_nhds (hmaps hx)))
    change superlinearRadialOperator (k : ℝ) v u x = normalizedSuperlinearBase k q (A x) at h
    rw [h]
    exact heq _ (hmaps hx)
  obtain ⟨h₀, h₁, h₂⟩ := hC hu hValue hf' hHold' heq'
  have hconst : C * (2 * M) = (2 * C) * M := by ring
  have htransport {H : SpineBase n → ℝ} {F : Point n → ℝ}
      (hF : EqOn (H ∘ A.symm) F (cylinder n (1 / 2)))
      (hHd : ∀ p ∈ W, ‖H p‖ ≤ (↑(C * (2 * M)) : ℝ) * r p ^ (α : ℝ))
      (hHh : HolderOnWith (C * (2 * M)) α H W) : Bound F := by
    refine ⟨fun p hp => ?_, fun p hp w hw => ?_⟩
    · have h := hHd _ (hW p hp)
      have he := hF hp
      change H (A.symm p) = F p at he
      simpa only [he, hhead, ContinuousLinearEquiv.apply_symm_apply, hconst] using h
    · have h := hHh.dist_le (hW p hp) (hW w hw)
      rw [dist_eq_norm, hconst] at h
      have hd : dist (A.symm p) (A.symm w) ≤ jointDist p w := by
        simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using
          spineBase_dist_le_jointDist (A.symm p) (A.symm w)
      have hpF := hF hp
      have hwF := hF hw
      change H (A.symm p) = F p at hpF
      change H (A.symm w) = F w at hwF
      rw [hpF, hwF] at h
      exact h.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg) (by positivity))
  let iota : Fin (n + 1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
  have hc (i : Fin (n + 1)) : A (e (iota i)) = coordDir n i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact spineBaseChart_basis_radial n
    · exact spineBaseChart_basis_tangent _
  have hqAt (p : Point n) (hp : p ∈ cylinder n (1 / 2)) : ContDiffAt ℝ 2 q (A (A.symm p)) := by
    have hp' : A (A.symm p) ∈ cylinder n 1 := by
      rw [A.apply_symm_apply]
      exact hsub hp
    exact hq.contDiffAt (hopen.mem_nhds hp')
  have hqeq : EqOn (u ∘ A.symm) q (cylinder n (1 / 2)) := by
    intro p hp
    change q (A (A.symm p)) = q p
    rw [A.apply_symm_apply]
  refine ⟨htransport hqeq h₀.1 h₀.2, ?_, ?_⟩
  · intro i
    refine htransport (H := fun x => r x * fderiv ℝ u x (e (iota i))) ?_ (h₁ (iota i)).1 (h₁ (iota i)).2
    intro p hp
    have h := ((hqAt p hp).differentiableAt (by norm_num)).hasFDerivAt.comp
      (A.symm p) A.toContinuousLinearMap.hasFDerivAt
    change r (A.symm p) * fderiv ℝ u (A.symm p) (e (iota i)) =
      p.1 * fderiv ℝ q p (coordDir n i)
    have hd := congrArg (fun L : SpineBase n →L[ℝ] ℝ => L (e (iota i))) h.fderiv
    change fderiv ℝ u (A.symm p) (e (iota i)) =
      fderiv ℝ q (A (A.symm p)) (A (e (iota i))) at hd
    rw [hhead, hd, hc i, A.apply_symm_apply]
  · intro i j
    let a := e (iota i)
    let b := e (iota j)
    refine htransport (H := fun x => r x ^ 2 * fderiv ℝ (fun y => fderiv ℝ u y b) x a)
      ?_ (h₂ (iota i) (iota j)).1 (h₂ (iota i) (iota j)).2
    intro p hp
    let x := A.symm p
    have huAt : ContDiffAt ℝ 2 u x := (hqAt p hp).comp x A.toContinuousLinearMap.contDiff.contDiffAt
    have hD := (huAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hFirst : fderiv ℝ (fun y => fderiv ℝ u y b) x a = fderiv ℝ (fderiv ℝ u) x a b :=
      congrArg (fun L : SpineBase n →L[ℝ] ℝ => L a)
        (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hD.hasFDerivAt).fderiv)
    change r x ^ 2 * fderiv ℝ (fun y => fderiv ℝ u y b) x a =
      p.1 ^ 2 * dirDeriv (coordDir n i) (dirDeriv (coordDir n j) q) p
    have hSecond := fderiv_fderiv_comp_clm_apply_of_contDiffAt A.toContinuousLinearMap q x a b (hqAt p hp)
    change fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ q) (A x) (A a) (A b) at hSecond
    rw [hFirst, hSecond, hhead, dirDeriv_dirDeriv_eq_secondFDeriv
      (hq.contDiffAt (hopen.mem_nhds (hsub hp)))]
    simp only [a, b, x, hc, ContinuousLinearEquiv.apply_symm_apply]

end

end Schauder
