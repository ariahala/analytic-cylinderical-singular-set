import TauCeti.Analysis.Holder.OpenSet
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! # Closedness of bounded Hölder jets in the uniform jet topology -/

namespace Schauder.Analyticity

open Filter TauCeti
open scoped NNReal Topology BoundedContinuousFunction

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {Ω : TopologicalSpace.Opens E} {α β : ℝ≥0}

private def reencodeHolderExponent (v : CkHolderSpaceOn k α Ω F)
    (hβ : MemHolder β (v.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) :
    CkHolderSpaceOn k β Ω F :=
  CkHolderSpaceOn.ofContDiffOn v.extend v.contDiffOn_extend
    (fun _ hi => ⟨‖v‖, v.norm_iteratedFDeriv_extend_le hi⟩) (by
      have he : (fun x : Ω => _root_.iteratedFDeriv ℝ k v.extend x) =
          (v.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) :=
        funext fun x => v.iteratedFDeriv_extend (Fin.last k) x
      rw [he]
      exact hβ)

private theorem iteratedFDeriv_reencodeHolderExponent (v : CkHolderSpaceOn k α Ω F)
    (hβ : MemHolder β (v.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F))
    (i : Fin (k + 1)) : (reencodeHolderExponent v hβ).iteratedFDeriv i = v.iteratedFDeriv i := by
  ext x
  simp only [reencodeHolderExponent, CkHolderSpaceOn.iteratedFDeriv_ofContDiffOn,
    CkHolderSpaceOn.iteratedFDeriv_extend]

private theorem cauchySeq_of_cauchySeq_iteratedFDeriv_zero
    (w : ℕ → CkHolderSpaceOn k 0 Ω F)
    (hw : ∀ i : Fin (k + 1), CauchySeq fun n => (w n).iteratedFDeriv i) : CauchySeq w := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ≥0 := ⟨ε / (2 * ((k : ℝ) + 3)), by positivity⟩
  have hδ : 0 < (δ : ℝ) := by change 0 < ε / (2 * ((k : ℝ) + 3)); positivity
  have hEventually (i : Fin (k + 1)) :
      ∀ᶠ N in atTop, ∀ m ≥ N, ∀ n ≥ N, dist ((w m).iteratedFDeriv i) ((w n).iteratedFDeriv i) < δ := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hw i) (δ : ℝ) hδ
    exact (eventually_ge_atTop N).mono fun _ h m hm n hn => hN m (h.trans hm) n (h.trans hn)
  obtain ⟨N, hN⟩ := (eventually_all.mpr hEventually).exists
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hdiff (i : Fin (k + 1)) : ‖(w m - w n).iteratedFDeriv i‖ ≤ (δ : ℝ) := by
    rw [← CkHolderSpaceOn.iteratedFDerivL_apply, map_sub]
    simp only [CkHolderSpaceOn.iteratedFDerivL_apply]
    apply (BoundedContinuousFunction.norm_le δ.coe_nonneg).2
    intro x
    rw [sub_apply, ← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (hN i m hm n hn).le
  have hpoint (i : Fin (k + 1)) (x : Ω) : ‖(w m - w n).iteratedFDeriv i x‖ ≤ (δ : ℝ) :=
    (((w m - w n).iteratedFDeriv i).norm_coe_le_norm x).trans (hdiff i)
  have hHold : HolderWith (2 * δ) 0
      ((w m - w n).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) :=
    holderWith_zero_of_nnnorm_le fun x => by exact_mod_cast hpoint (Fin.last k) x
  have hnorm := CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (f := w m - w n) (M := fun _ => (δ : ℝ)) (fun _ => δ.coe_nonneg) hpoint hHold
  refine hnorm.trans_lt ?_
  have hd : 0 < (k : ℝ) + 3 := by positivity
  have he : (∑ _ : Fin (k + 1), (δ : ℝ)) + (↑(2 * δ) : ℝ) = ε / 2 := by
    have htwice : (↑(2 * δ : ℝ≥0) : ℝ) = 2 * (δ : ℝ) := rfl
    have hδeq : (δ : ℝ) = ε / (2 * ((k : ℝ) + 3)) := rfl
    rw [htwice]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    calc
      _ = ((k : ℝ) + 3) * (δ : ℝ) := by ring
      _ = _ := by rw [hδeq]; field_simp [hd.ne'] <;> ring
  rw [he]
  exact half_lt_self hε

variable [CompleteSpace F]

/-- A uniformly bounded sequence of `C^{k,α}` heights whose derivative fields
are Cauchy in the supremum norm has a `C^{k,α}` limit with those jet fields.
The limit is uniformly bounded in terms of the common original bound. -/
theorem exists_holderHeight_of_cauchySeq_iteratedFDeriv
    (u : ℕ → CkHolderSpaceOn k α Ω F) (B : ℝ≥0) (hB : ∀ n, ‖u n‖ ≤ B)
    (hC : ∀ i : Fin (k + 1), CauchySeq fun n => (u n).iteratedFDeriv i) :
    ∃ v : CkHolderSpaceOn k α Ω F, ‖v‖ ≤ ((k : ℝ) + 2) * (B : ℝ) ∧
      ∀ i : Fin (k + 1), Tendsto (fun n => (u n).iteratedFDeriv i) atTop (𝓝 (v.iteratedFDeriv i)) := by
  have hzero (n : ℕ) : MemHolder 0 ((u n).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
    apply (holderWith_zero_of_nnnorm_le (M := ‖(u n).iteratedFDeriv (Fin.last k)‖₊) ?_).memHolder
    intro x
    exact_mod_cast ((u n).iteratedFDeriv (Fin.last k)).norm_coe_le_norm x
  let w (n : ℕ) : CkHolderSpaceOn k 0 Ω F := reencodeHolderExponent (u n) (hzero n)
  have hw (n : ℕ) (i : Fin (k + 1)) : (w n).iteratedFDeriv i = (u n).iteratedFDeriv i :=
    iteratedFDeriv_reencodeHolderExponent (u n) _ i
  have hWC : CauchySeq w := cauchySeq_of_cauchySeq_iteratedFDeriv_zero w
    (fun i => by simpa only [hw] using hC i)
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hWC
  have hfields (i : Fin (k + 1)) :
      Tendsto (fun n => (u n).iteratedFDeriv i) atTop (𝓝 (v₀.iteratedFDeriv i)) := by
    have h := ((CkHolderSpaceOn.iteratedFDerivL i).continuous.tendsto v₀).comp hv₀
    simpa only [Function.comp_def, CkHolderSpaceOn.iteratedFDerivL_apply, hw] using h
  have hpt (i : Fin (k + 1)) (x : Ω) :
      Tendsto (fun n => (u n).iteratedFDeriv i x) atTop (𝓝 (v₀.iteratedFDeriv i x)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hfields i)).tendsto_at x
  have hHolder : HolderWith B α (v₀.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
    apply HolderWith.of_tendsto (u := fun n x => (u n).iteratedFDeriv (Fin.last k) x)
      (hpt (Fin.last k))
    refine Eventually.of_forall fun n => (u n).memHolder_iteratedFDeriv.holderWith.mono ?_
    exact_mod_cast ((u n).nnHolderNorm_iteratedFDeriv_le.trans (hB n))
  let v : CkHolderSpaceOn k α Ω F := reencodeHolderExponent v₀ hHolder.memHolder
  have hv (i : Fin (k + 1)) : v.iteratedFDeriv i = v₀.iteratedFDeriv i :=
    iteratedFDeriv_reencodeHolderExponent v₀ _ i
  have hpoint (i : Fin (k + 1)) (x : Ω) : ‖v.iteratedFDeriv i x‖ ≤ (B : ℝ) := by
    rw [hv]
    exact le_of_tendsto (hpt i x).norm (Eventually.of_forall fun n =>
      (((u n).iteratedFDeriv i).norm_coe_le_norm x).trans ((u n).norm_iteratedFDeriv_le i |>.trans (hB n)))
  refine ⟨v, ?_, fun i => by rw [hv]; exact hfields i⟩
  have hV : HolderWith B α (v.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
    rw [hv]
    exact hHolder
  calc
    ‖v‖ ≤ (∑ _ : Fin (k + 1), (B : ℝ)) + (B : ℝ) :=
      CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
        (f := v) (M := fun _ => (B : ℝ)) (fun _ => B.coe_nonneg) hpoint hV
    _ = ((k : ℝ) + 2) * (B : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end

end Schauder.Analyticity
