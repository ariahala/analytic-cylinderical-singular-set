import TauCeti.Analysis.Holder.OpenSet

/-! # Fréchet derivatives of Hölder functions on open charts -/

namespace Schauder.Analyticity

open Filter TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {k : ℕ} {α : ℝ≥0}

private theorem iteratedFDeriv_fderiv_eq_curry (f : E → F) (x : E) (i : ℕ) :
    iteratedFDeriv ℝ i (fderiv ℝ f) x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (iteratedFDeriv ℝ (i + 1) f x) := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem holderOnWith_chartFDeriv (u : CkHolderSpaceOn (k + 1) α Ω F) :
    HolderOnWith (nnHolderNorm α (u.iteratedFDeriv (Fin.last (k + 1)))) α
      (iteratedFDeriv ℝ k (fderiv ℝ u.extend)) Ω := by
  intro x hx y hy
  rw [iteratedFDeriv_fderiv_eq_curry, iteratedFDeriv_fderiv_eq_curry]
  exact (continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.edist_eq _ _ |>.trans_le
    (u.holderOnWith_iteratedFDeriv_extend.edist_le hx hy)

private def chartFDeriv (u : CkHolderSpaceOn (k + 1) α Ω F) :
    CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  CkHolderSpaceOn.ofContDiffOn (fderiv ℝ u.extend)
    (u.contDiffOn_extend.fderiv_of_isOpen Ω.isOpen (by norm_cast))
    (fun i hi => ⟨‖u‖, fun x => by
      rw [norm_iteratedFDeriv_fderiv]
      exact u.norm_iteratedFDeriv_extend_le (Nat.succ_le_succ hi) x⟩)
    (HolderOnWith.holderWith (holderOnWith_chartFDeriv u)).memHolder

private theorem chartFDeriv_apply (u : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    chartFDeriv u x = fderiv ℝ u.extend x :=
  CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

private theorem chartFDeriv_apply_of_rep (u : CkHolderSpaceOn (k + 1) α Ω F)
    {f : E → F} (hf : ∀ x : Ω, f x = u x) (x : Ω) :
    chartFDeriv u x = fderiv ℝ f x := by
  have h : u.extend =ᶠ[𝓝 (x : E)] f := by
    filter_upwards [Ω.isOpen.mem_nhds x.property] with y hy
    exact (u.extend_apply ⟨y, hy⟩).trans (hf ⟨y, hy⟩).symm
  exact (chartFDeriv_apply u x).trans h.fderiv_eq

private theorem chartDifferentiableAt_extend (u : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    DifferentiableAt ℝ u.extend x := by
  apply (u.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds x.property)).differentiableAt
  exact_mod_cast Nat.succ_ne_zero k

/-- The Fréchet derivative is a bounded linear map from `C^{k+1,α}` to
`C^{k,α}` on an open chart. -/
def chartFDerivL : CkHolderSpaceOn (k + 1) α Ω F →L[ℝ] CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := chartFDeriv
      map_add' := fun u v => by
        apply CkHolderSpaceOn.ext
        intro x
        rw [chartFDeriv_apply_of_rep (u + v) (f := u.extend + v.extend) (fun y => by
          rw [Pi.add_apply, u.extend_apply, v.extend_apply, CkHolderSpaceOn.coe_add, Pi.add_apply])]
        rw [fderiv_add (chartDifferentiableAt_extend u x) (chartDifferentiableAt_extend v x),
          CkHolderSpaceOn.coe_add, Pi.add_apply, chartFDeriv_apply, chartFDeriv_apply]
      map_smul' := fun a u => by
        apply CkHolderSpaceOn.ext
        intro x
        rw [chartFDeriv_apply_of_rep (a • u) (f := a • u.extend) (fun y => by
          rw [Pi.smul_apply, u.extend_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply])]
        rw [fderiv_const_smul (chartDifferentiableAt_extend u x) a, CkHolderSpaceOn.coe_smul,
          Pi.smul_apply, chartFDeriv_apply]
        rfl }
    ((k : ℝ) + 2) fun u => by
      have he := (chartFDeriv u).iteratedFDeriv_eq (fun x => (chartFDeriv_apply u x).symm)
      change ‖chartFDeriv u‖ ≤ _
      refine (CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
        (M := fun _ => ‖u‖) (fun _ => norm_nonneg _) (fun i x => ?_)
        (K := nnHolderNorm α (u.iteratedFDeriv (Fin.last (k + 1)))) ?_).trans ?_
      · rw [← he i x, norm_iteratedFDeriv_fderiv]
        exact u.norm_iteratedFDeriv_extend_le (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt)) x
      · intro x y
        rw [← he (Fin.last k) x, ← he (Fin.last k) y]
        exact (holderOnWith_chartFDeriv u).edist_le x.property y.property
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith [u.nnHolderNorm_iteratedFDeriv_le]

/-- The derivative map computes the Fréchet derivative of any ambient
representative on the chart. -/
theorem chartFDerivL_apply_of_rep (u : CkHolderSpaceOn (k + 1) α Ω F)
    {f : E → F} (hf : ∀ x : Ω, f x = u x) (x : Ω) :
    chartFDerivL u x = fderiv ℝ f x :=
  chartFDeriv_apply_of_rep u hf x

end

end Schauder.Analyticity
