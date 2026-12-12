import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open scoped BigOperators

theorem norm_linkSecondJetTrace_le {l d r : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hr : 2 ≤ r) (u : LinkSobolev A r) :
    ‖(WithLp.toLp 2 (fun t : LinkJetIndex A 0 =>
      ∑ a : Fin d, linkJetComponent A u 2 hr t.2.1 (fun _ => a)) :
      LinkJetL2 A 0)‖ ≤ (d : ℝ) * ‖u‖ := by
  let j (a : Fin d) : LinkJetIndex A 0 ↪ LinkJetIndex A r :=
    { toFun := fun t => ⟨⟨2, Nat.lt_succ_of_le hr⟩, (t.2.1, fun _ => a)⟩
      inj' := by
        rintro ⟨i, c, I⟩ ⟨i', c', I'⟩ h
        have hc : c = c' := congrArg (fun t : LinkJetIndex A r => t.2.1) h
        have hzero (k : Fin (0 + 1)) : k = 0 := by
          apply Fin.ext
          change k.val = 0
          have hk := k.isLt
          omega
        have hi : i = i' := (hzero i).trans (hzero i').symm
        subst i'
        subst c'
        have hi₀ : i = (0 : Fin (0 + 1)) := hzero i
        subst i
        have hI : I = I' := by
          funext b
          exact Fin.elim0 b
        subst I'
        rfl }
  let traceDir (a : Fin d) : LinkJetL2 A 0 :=
    WithLp.toLp 2 (fun t : LinkJetIndex A 0 =>
      linkJetComponent A u 2 hr t.2.1 (fun _ => a))
  have hdir (a : Fin d) : ‖traceDir a‖ ≤ ‖u‖ := by
    change ‖traceDir a‖ ≤ ‖u.val‖
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    change (∑ t : LinkJetIndex A 0, ‖u.val (j a t)‖ ^ 2) ≤
      ∑ t : LinkJetIndex A r, ‖u.val t‖ ^ 2
    rw [← Finset.sum_map Finset.univ (j a) (fun t => ‖u.val t‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have hsum (S : Finset (Fin d)) :
      (WithLp.toLp 2 (fun t : LinkJetIndex A 0 =>
        ∑ a ∈ S, linkJetComponent A u 2 hr t.2.1 (fun _ => a)) :
        LinkJetL2 A 0) = ∑ a ∈ S, traceDir a := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty] <;> rfl
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, ← ih] <;> rfl
  rw [hsum Finset.univ]
  calc
    ‖∑ a : Fin d, traceDir a‖ ≤ ∑ a : Fin d, ‖traceDir a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin d, ‖u‖ := Finset.sum_le_sum fun a _ => hdir a
    _ = (d : ℝ) * ‖u‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Schauder
