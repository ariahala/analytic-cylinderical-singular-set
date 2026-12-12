import Schauder.Geometry.Link.Sobolev.LinkSobolevOperator

namespace Schauder

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Contract the stored second-order jet into the order-zero ambient jet space. -/
theorem exists_linkSobolev_secondJetTrace {l d r : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hr : 2 ≤ r) :
    ∃ T : LinkSobolev A r →L[ℝ] LinkJetL2 A 0,
      ∀ (u : LinkSobolev A r) (i : Fin A.count),
        ∀ᵐ p ∂(volume : Measure (Vec l)),
          (T u ⟨0, (i, Fin.elim0)⟩) p =
            ∑ a : Fin d, (linkJetComponent A u 2 hr i (fun _ => a)) p := by
  let idx (i : Fin A.count) (a : Fin d) : LinkJetIndex A r :=
    ⟨⟨2, Nat.lt_succ_of_le hr⟩, (i, fun _ => a)⟩
  let C (i : Fin A.count) (a : Fin d) :
      LinkSobolev A r →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) := by
    let P : LinkSobolev A r →ₗ[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
      { toFun := fun u => u.val (idx i a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine P.mkContinuous 1 (fun u => ?_)
    change ‖u.val (idx i a)‖ ≤ 1 * ‖u.val‖
    rw [one_mul]
    apply PiLp.norm_apply_le
  let S (i : Fin A.count) :
      LinkSobolev A r →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
    ∑ a : Fin d, C i a
  let T : LinkSobolev A r →L[ℝ] LinkJetL2 A 0 :=
    { toFun := fun u => WithLp.toLp 2 (fun t : LinkJetIndex A 0 => S t.2.1 u)
      map_add' := by
        intro u v
        change WithLp.toLp 2 (fun t : LinkJetIndex A 0 => S t.2.1 (u + v)) =
          WithLp.toLp 2 (fun t : LinkJetIndex A 0 => S t.2.1 u + S t.2.1 v)
        apply congrArg (WithLp.toLp 2)
        funext t
        exact (S t.2.1).map_add u v
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (fun t : LinkJetIndex A 0 => S t.2.1 (c • u)) =
          WithLp.toLp 2 (fun t : LinkJetIndex A 0 => c • S t.2.1 u)
        apply congrArg (WithLp.toLp 2)
        funext t
        exact (S t.2.1).map_smul c u
      cont := by
        have h : Continuous (fun (u : LinkSobolev A r) (t : LinkJetIndex A 0) =>
            S t.2.1 u) :=
          continuous_pi fun t => (S t.2.1).continuous
        have hto : Continuous (WithLp.toLp 2 :
            (LinkJetIndex A 0 → Lp (Vec d) 2 (volume : Measure (Vec l))) →
              LinkJetL2 A 0) := by
          apply PiLp.continuous_toLp
        exact hto.comp h }
  refine ⟨T, ?_⟩
  intro u i
  let f (a : Fin d) := linkJetComponent A u 2 hr i (fun _ => a)
  have hC (a : Fin d) : C i a u = f a := rfl
  have hsum (s : Finset (Fin d)) :
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        (∑ a ∈ s, f a) p = ∑ a ∈ s, (f a) p := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        apply Lp.coeFn_zero
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with p hadd hs
        change (f a + (∑ b ∈ s, f b)) p = (f a) p + (∑ b ∈ s, f b) p at hadd
        rw [hadd, hs]
  change ∀ᵐ p ∂(volume : Measure (Vec l)),
    ((∑ a : Fin d, C i a) u) p = ∑ a : Fin d, (f a) p
  simpa only [ContinuousLinearMap.sum_apply, hC] using hsum Finset.univ

end

end Schauder
