import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets

/-! # Comparing the endpoint charts of a smooth family on a short interval -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A jet at a point pulls back along a continuous linear map by precomposition
in each argument. Only finite regularity in a neighborhood of the image is needed. -/
theorem iteratedFDeriv_comp_linear_at (L : E →L[ℝ] X) (f : X → Y) (p : E) (j : ℕ)
    (hf : ContDiffAt ℝ j f (L p)) :
    iteratedFDeriv ℝ j (f ∘ L) p =
      (iteratedFDeriv ℝ j f (L p)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hU, hsm⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV, hp⟩ := _root_.mem_nhds_iff.mp hU
  have hpre := hV.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hsm.mono hVU) hV.uniqueDiffOn
    hpre.uniqueDiffOn hp (i := j) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen _ hpre hp, iteratedFDerivWithin_of_isOpen _ hV hp] at he

/-- The spatial derivatives of a slice are the joint derivatives restricted to spatial
vectors. This identity also holds for order zero. -/
theorem iteratedFDeriv_fixed_first (f : ℝ × E → Y) (t : ℝ) (x : E) (j : ℕ)
    (hf : ContDiffAt ℝ j f (t,x)) :
    iteratedFDeriv ℝ j (fun e => f (t,e)) x =
      (iteratedFDeriv ℝ j f (t,x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let shift := fun v : ℝ × E => (t, (0 : E)) + v
  have hshift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have hpt : shift (L x) = (t, x) := by simp [shift,L]
  have h := iteratedFDeriv_comp_linear_at L (f ∘ shift) x j
    ((hpt.symm ▸ hf).comp (L x) (hshift.contDiffAt.of_le (by simp)))
  have heq : (fun e => f (t,e)) = (f ∘ shift) ∘ L := by funext e; simp [shift,L]
  rw [heq, h]
  change (iteratedFDeriv ℝ j (fun v => f ((t,0) + v)) (L x)).compContinuousLinearMap _ = _
  rw [iteratedFDeriv_comp_add_left, show (t,0) + L x = (t,x) from hpt]

/-- Spatial jets of the endpoint difference gain the length of the parameter interval.
The mean value estimate compares the joint jets along the interval at fixed spatial
position before restricting their arguments to spatial directions. -/
theorem norm_iteratedFDeriv_sub_slices_le {f : ℝ × E → Y} {a : ℝ} (ha : 0 ≤ a)
    (x : E) (j : ℕ) (M : ℝ)
    (hf : ∀ t ∈ Icc 0 a, ContDiffAt ℝ ∞ f (t,x))
    (hjet : ∀ t ∈ Icc 0 a, ‖iteratedFDeriv ℝ (j+1) f (t,x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun e => f (a,e) - f (0,e)) x‖ ≤ M*a := by
  have hzero : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha⟩
  have hend : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  let H := iteratedFDeriv ℝ j f
  have hd (t : ℝ) (ht : t ∈ Icc 0 a) : DifferentiableAt ℝ H (t,x) :=
    ((hf t ht).of_le (show ((j+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have hdt (t : ℝ) (ht : t ∈ Icc 0 a) : HasFDerivAt (fun s => H (s,x))
      ((fderiv ℝ H (t,x)).comp (ContinuousLinearMap.inl ℝ ℝ E)) t :=
    (hd t ht).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)
  have hbd (t : ℝ) (ht : t ∈ Icc 0 a) : ‖fderiv ℝ (fun s => H (s,x)) t‖ ≤ M := by
    rw [(hdt t ht).fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℝ E)).trans
    simpa only [H, norm_fderiv_iteratedFDeriv] using hjet t ht
  have hdist := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hdt t ht).differentiableAt) hbd (convex_Icc (0:ℝ) a) hzero hend
  rw [sub_zero, Real.norm_of_nonneg ha] at hdist
  have hs (t : ℝ) (ht : t ∈ Icc 0 a) : ContDiffAt ℝ j (fun e => f (t,e)) x :=
    ((hf t ht).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  change ‖iteratedFDeriv ℝ j ((fun e => f (a,e)) - fun e => f (0,e)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hs a hend) (hs 0 hzero),
    iteratedFDeriv_fixed_first f a x j ((hf a hend).of_le (by simp)),
    iteratedFDeriv_fixed_first f 0 x j ((hf 0 hzero).of_le (by simp))]
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let D := H (a,x) - H (0,x)
  change ‖(H (a,x)).compContinuousLinearMap (fun _ => L) -
    (H (0,x)).compContinuousLinearMap (fun _ => L)‖ ≤ _
  have hsub : (H (a,x)).compContinuousLinearMap (fun _ => L) -
      (H (0,x)).compContinuousLinearMap (fun _ => L) = D.compContinuousLinearMap (fun _ => L) := by
    ext u
    rfl
  rw [hsub]
  apply (D.norm_compContinuousLinearMap_le (fun _ => L)).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hdist
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E) (n := j)

/-- On a convex spatial chart, uniform joint jets through order `N+2` give a
`C^{N,γ}` bound for the difference at times zero and `a`, linear in `a`. -/
theorem horizontalHolderBound_sub_slices {S : Set E} (hS : Convex ℝ S) {f : ℝ × E → Y}
    {a M γ : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (N : ℕ)
    (hf : ∀ t ∈ Icc 0 a, ∀ x ∈ S, ContDiffAt ℝ ∞ f (t,x))
    (hjet : ∀ j, 1 ≤ j → j ≤ N+2 → ∀ t ∈ Icc 0 a, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ j f (t,x)‖ ≤ M) :
    HorizontalHolderBound S (fun e => f (a,e) - f (0,e)) N γ (2*(M*a)) := by
  apply horizontalHolderBound_of_succ hS _ (mul_nonneg hM ha) hγ hγ₁
  · intro j hj x hx
    exact norm_iteratedFDeriv_sub_slices_le ha x j M (fun t ht => hf t ht x hx)
      (fun t ht => hjet (j+1) (by omega) (by omega) t ht x hx)
  · intro x hx
    exact ((hf a ⟨ha, le_rfl⟩ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).sub
      ((hf 0 ⟨le_rfl, ha⟩ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id))

end

end Schauder.Analyticity
