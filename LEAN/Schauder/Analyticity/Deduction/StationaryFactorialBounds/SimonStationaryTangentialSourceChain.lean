import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceJets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Splitting the highest signed difference in an ordered-partition chain rule -/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators ContDiff

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The positive-order chain rule, with its unique undivided input jet written
separately. The other terms only use proper subcollections of the directions. -/
def stationarySourceChainJet {m : ℕ} (Q : E → F) (w top : E)
    (z : (c : OrderedFinpartition m) → Fin c.length → E) : F :=
  fderiv ℝ Q w top + ∑ c : OrderedFinpartition m with 2 ≤ c.length,
    iteratedFDeriv ℝ c.length Q w (z c)

/-- Identification with the actual iterated derivative, evaluated on an ordered
tuple of directions. Only derivatives up to this finite order are required. -/
theorem stationarySourceChainJet_eq_iteratedFDeriv {m : ℕ} (hm : 0 < m)
    {Q : E → F} {g : G → E} {p : G} (hQ : ContDiffAt ℝ m Q (g p))
    (hg : ContDiffAt ℝ m g p) (v : Fin m → G) :
    stationarySourceChainJet Q (g p) (iteratedFDeriv ℝ m g p v)
      (fun c i => iteratedFDeriv ℝ (c.partSize i) g p (v ∘ c.emb i)) =
      iteratedFDeriv ℝ m (Q ∘ g) p v := by
  let L := fderiv ℝ Q (g p)
  let U := Q - (L : E → F)
  have hU : ContDiffAt ℝ m U (g p) := hQ.sub L.contDiff.contDiffAt
  have hzero : fderiv ℝ U (g p) = 0 := by
    change fderiv ℝ (Q - (L : E → F)) (g p) = 0
    rw [fderiv_sub (hQ.differentiableAt (by exact_mod_cast hm.ne')) L.differentiableAt,
      L.fderiv, sub_self]
  have hc : iteratedFDeriv ℝ m (U ∘ g) p = iteratedFDeriv ℝ m (Q ∘ g) p -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m g p) := by
    change iteratedFDeriv ℝ m (Q ∘ g - L ∘ g) p = _
    rw [iteratedFDeriv_sub_apply (hQ.comp p hg) (L.contDiff.contDiffAt.comp p hg),
      L.iteratedFDeriv_comp_left hg le_rfl]
  have hhigh (i : ℕ) (hi : 2 ≤ i) :
      iteratedFDeriv ℝ i (L : E → F) (g p) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hL : fderiv ℝ (L : E → F) = fun _ => L := funext fun _ => L.fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hL,
      iteratedFDeriv_const_of_ne (show j ≠ 0 by omega)]
    change (continuousMultilinearCurryRightEquiv' ℝ j E F).symm 0 = 0
    ext w
    simp
  let z (c : OrderedFinpartition m) (i : Fin c.length) :=
    iteratedFDeriv ℝ (c.partSize i) g p (v ∘ c.emb i)
  have hsum : iteratedFDeriv ℝ m (U ∘ g) p v =
      ∑ c : OrderedFinpartition m with 2 ≤ c.length, iteratedFDeriv ℝ c.length Q (g p) (z c) := by
    rw [iteratedFDeriv_comp hU hg le_rfl]
    simp only [sum_apply, FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    change iteratedFDeriv ℝ c.length U (g p) (z c) = _
    by_cases hi : 2 ≤ c.length
    · rw [ite_eq_left hi]
      change iteratedFDeriv ℝ c.length (Q - (L : E → F)) (g p) (z c) = _
      rw [iteratedFDeriv_sub_apply (hQ.of_le (by exact_mod_cast c.length_le)) L.contDiff.contDiffAt,
        hhigh _ hi, sub_zero]
    · rw [ite_eq_right hi]
      have hone : c.length = 1 := by have := c.length_pos hm; omega
      have hz : iteratedFDeriv ℝ c.length U (g p) = 0 := norm_le_zero_iff.mp (by
        rw [hone,norm_iteratedFDeriv_one,hzero,norm_zero])
      rw [hz,zero_apply]
  have H := congrArg (fun B : G [×m]→L[ℝ] F => B v) hc
  change iteratedFDeriv ℝ m (U ∘ g) p v =
    iteratedFDeriv ℝ m (Q ∘ g) p v - L (iteratedFDeriv ℝ m g p v) at H
  rw [hsum] at H
  exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp H)

/-- Subtract the small linearization from a signed difference of the full
chain rule. The explicit bound uses unscaled jets through order m and scaled
differences of proper subjets only. Hence the coefficient of the highest
difference is independent of m. -/
theorem norm_smul_sub_stationarySourceChainJet_sub_linear_le [CompleteSpace F] {m : ℕ} {Q : E → F}
    {r : ℝ} (ha : AnalyticOnNhd ℝ Q (ball 0 r)) {u v : E} (hu : u ∈ ball 0 r)
    (hv : v ∈ ball 0 r) (B : ℕ → ℝ)
    (hB : ∀ w ∈ ball 0 r, ∀ i, ‖iteratedFDeriv ℝ i Q w‖ ≤ B i)
    (x y : E) (z z' : (c : OrderedFinpartition m) → Fin c.length → E) (a : ℝ) :
    ‖a • (stationarySourceChainJet Q u x z - stationarySourceChainJet Q v y z') -
        fderiv ℝ Q u (a • (x-y))‖ ≤
      B 2 * ‖a • (u-v)‖ * ‖y‖ +
      ∑ c : OrderedFinpartition m with 2 ≤ c.length,
        (B (c.length+1)*‖a • (u-v)‖*(∏ i, ‖z' c i‖) +
          B c.length*(c.length:ℝ)*(max ‖z c‖ ‖z' c‖)^(c.length-1)*‖a • (z c-z' c)‖) := by
  let s := Finset.univ.filter (fun c : OrderedFinpartition m => 2 ≤ c.length)
  let g (c : OrderedFinpartition m) := iteratedFDeriv ℝ c.length Q u (z c)
  let h (c : OrderedFinpartition m) := iteratedFDeriv ℝ c.length Q v (z' c)
  have hsum : a • ((∑ c ∈ s, g c) - ∑ c ∈ s, h c) = ∑ c ∈ s, a • (g c - h c) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  have heq : a • (stationarySourceChainJet Q u x z - stationarySourceChainJet Q v y z') -
      fderiv ℝ Q u (a • (x-y)) =
      (a • (fderiv ℝ Q u x - fderiv ℝ Q v y) - fderiv ℝ Q u (a • (x-y))) +
      ∑ c ∈ s, a • (g c-h c) := by
    rw [← hsum]
    change a • ((_ + _) - (_ + _)) - _ = _
    rw [add_sub_add_comm, smul_add]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  refine add_le_add (norm_smul_sub_fderiv_apply_sub_linear_le ha (fun w hw => hB w hw 2)
    hu hv x y a) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_))
  exact norm_smul_sub_iteratedFDeriv_apply_le ha c.length (hB u hu _) (fun w hw => hB w hw _)
    hu hv (z c) (z' c) a

end
end Schauder.Analyticity
