import TauCeti.Analysis.Holder.OpenSet
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Pointwise linear operations on Hölder functions on an open set -/

namespace Schauder.Analyticity

open TauCeti TopologicalSpace
open scoped NNReal ContDiff

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Opens E} {k : ℕ} {α : ℝ≥0}

/-- Evaluation at a point of an open Hölder chart is bounded by the chart norm. -/
def chartHolderEvalL (p : Ω) : CkHolderSpaceOn k α Ω F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => u p
      map_add' := fun u v => congrFun (CkHolderSpaceOn.coe_add u v) p
      map_smul' := fun c u => congrFun (CkHolderSpaceOn.coe_smul c u) p }
    1 fun u => by
      change ‖u p‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using u.norm_apply_le p

@[simp]
theorem chartHolderEvalL_apply (p : Ω) (u : CkHolderSpaceOn k α Ω F) :
    chartHolderEvalL p u = u p := rfl

private theorem chartHolderCompLeft_holderOnWith (L : F →L[ℝ] G) (f : CkHolderSpaceOn k α Ω F) :
    HolderOnWith (‖ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F G L‖₊ *
      nnHolderNorm α (f.iteratedFDeriv (Fin.last k))) α (iteratedFDeriv ℝ k (L ∘ f.extend)) Ω := by
  let ℒ := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F G L
  have h (x : E) (hx : x ∈ Ω) : iteratedFDeriv ℝ k (L ∘ f.extend) x =
      ℒ (iteratedFDeriv ℝ k f.extend x) := by
    rw [L.iteratedFDeriv_comp_left (f.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds hx)) (by simp)]
    rfl
  have hH := ℒ.lipschitzWith.holderWith.comp_holderOnWith f.holderOnWith_iteratedFDeriv_extend
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using
    hH.congr (fun x hx => (h x hx).symm)

private theorem chartHolderCompLeft_norm (L : F →L[ℝ] G) (f : CkHolderSpaceOn k α Ω F)
    {i : ℕ} (hi : i ≤ k) (p : Ω) : ‖iteratedFDeriv ℝ i (L ∘ f.extend) p‖ ≤ ‖L‖ * ‖f‖ :=
  (L.norm_iteratedFDeriv_comp_left
    (f.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds p.property)) (by exact_mod_cast hi)).trans
      (mul_le_mul_of_nonneg_left (f.norm_iteratedFDeriv_extend_le hi p) (norm_nonneg L))

private def chartHolderCompLeft (L : F →L[ℝ] G) (f : CkHolderSpaceOn k α Ω F) :
    CkHolderSpaceOn k α Ω G :=
  CkHolderSpaceOn.ofContDiffOn (L ∘ f.extend) (L.contDiff.comp_contDiffOn f.contDiffOn_extend)
    (fun _ hi => ⟨_, chartHolderCompLeft_norm L f hi⟩)
    (HolderOnWith.holderWith (chartHolderCompLeft_holderOnWith L f)).memHolder

private theorem chartHolderCompLeft_apply (L : F →L[ℝ] G) (f : CkHolderSpaceOn k α Ω F)
    (p : Ω) : chartHolderCompLeft L f p = L (f p) := by
  change CkHolderSpaceOn.ofContDiffOn _ _ _ _ _ = _
  simpa only [Function.comp_apply, CkHolderSpaceOn.extend_apply] using
    CkHolderSpaceOn.ofContDiffOn_apply (L ∘ f.extend) _ _ _ p

/-- A fixed continuous linear map acts pointwise by a continuous linear map
on every finite-order open Hölder chart space. -/
def chartHolderCompLeftL (L : F →L[ℝ] G) : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceOn k α Ω G :=
  LinearMap.mkContinuous
    { toFun := chartHolderCompLeft L
      map_add' := fun u v => by
        apply CkHolderSpaceOn.ext
        intro p
        simp only [chartHolderCompLeft_apply, CkHolderSpaceOn.coe_add, Pi.add_apply, map_add]
      map_smul' := fun c u => by
        apply CkHolderSpaceOn.ext
        intro p
        simp only [chartHolderCompLeft_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply, map_smul]
        rfl }
    (((k : ℝ) + 1) * ‖L‖ +
      ‖ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F G L‖) fun f => by
      let ℒ := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F G L
      have he := (chartHolderCompLeft L f).iteratedFDeriv_eq
        (g := L ∘ f.extend) (fun p => by simp [chartHolderCompLeft_apply])
      change ‖chartHolderCompLeft L f‖ ≤ _
      refine (CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
        (M := fun _ => ‖L‖ * ‖f‖) (fun _ => by positivity) (fun i p => ?_)
        (K := ‖ℒ‖₊ * nnHolderNorm α (f.iteratedFDeriv (Fin.last k))) ?_).trans ?_
      · rw [← he i p]
        exact chartHolderCompLeft_norm L f (Nat.lt_succ_iff.mp i.isLt) p
      · intro x y
        rw [← he (Fin.last k) x, ← he (Fin.last k) y]
        exact (chartHolderCompLeft_holderOnWith L f).edist_le x.property y.property
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h := mul_le_mul_of_nonneg_left f.nnHolderNorm_iteratedFDeriv_le (norm_nonneg ℒ)
        change _ ≤ (((k : ℝ) + 1) * ‖L‖ + ‖ℒ‖) * ‖f‖
        nlinarith only [h]

@[simp]
theorem chartHolderCompLeftL_apply (L : F →L[ℝ] G) (f : CkHolderSpaceOn k α Ω F) (p : Ω) :
    chartHolderCompLeftL L f p = L (f p) := chartHolderCompLeft_apply L f p

end

end Schauder.Analyticity
