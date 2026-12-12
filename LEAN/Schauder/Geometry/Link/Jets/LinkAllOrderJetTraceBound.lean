import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Schauder.Geometry.Link.Sobolev.LinkSobolev
import Schauder.Geometry.Link.Jets.LinkSecondJetTraceBound

namespace Schauder

open scoped BigOperators

noncomputable section

/-- Trace the two innermost derivative slots while retaining every outer derivative order through `s`. -/
theorem exists_linkJetTraceCLM {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (s : ℕ) :
    ∃ T : LinkJetL2 A (s + 2) →L[ℝ] LinkJetL2 A s,
      (∀ (u : LinkJetL2 A (s + 2)) (t : LinkJetIndex A s),
        (T u) t = ∑ a : Fin d,
          u ⟨⟨t.1.val + 2, by omega⟩,
            (t.2.1, Fin.snoc (Fin.snoc t.2.2 a) a)⟩) ∧
      (∀ u : LinkJetL2 A (s + 2), ‖T u‖ ≤ Real.sqrt (d : ℝ) * ‖u‖) := by
  classical
  let idx (x : LinkJetIndex A s × Fin d) : LinkJetIndex A (s + 2) :=
    ⟨⟨x.1.1.val + 2, by omega⟩,
      (x.1.2.1, Fin.snoc (Fin.snoc x.1.2.2 x.2) x.2)⟩
  have hidx : Function.Injective idx := by
    rintro ⟨⟨j, c, I⟩, a⟩ ⟨⟨j', c', I'⟩, a'⟩ h
    have hj : j = j' := by
      apply Fin.ext
      have hv := congrArg (fun q : LinkJetIndex A (s + 2) => q.1.val) h
      change j.val + 2 = j'.val + 2 at hv
      exact Nat.add_right_cancel hv
    subst j'
    change
      (⟨⟨j.val + 2, _⟩, (c, Fin.snoc (Fin.snoc I a) a)⟩ :
        LinkJetIndex A (s + 2)) =
      ⟨⟨j.val + 2, _⟩, (c', Fin.snoc (Fin.snoc I' a') a')⟩ at h
    have hp :
        ((c, Fin.snoc (Fin.snoc I a) a) :
          Fin A.count × (Fin (j.val + 2) → Fin d)) =
        (c', Fin.snoc (Fin.snoc I' a') a') := by
      injection h <;> first | assumption | exact eq_of_heq (by assumption)
    have hc : c = c' := congrArg Prod.fst hp
    have hslots := congrArg Prod.snd hp
    have ha : a = a' := by
      simpa only [Fin.snoc_last] using congrFun hslots (Fin.last (j.val + 1))
    have hI : I = I' := by
      funext b
      simpa only [Fin.snoc_castSucc] using congrFun hslots b.castSucc.castSucc
    subst c'
    subst a'
    subst I'
    rfl
  let e : LinkJetIndex A s × Fin d ↪ LinkJetIndex A (s + 2) := ⟨idx, hidx⟩
  let P : LinkJetL2 A (s + 2) →ₗ[ℝ] LinkJetL2 A s :=
    { toFun := fun u => WithLp.toLp 2 (fun t : LinkJetIndex A s =>
        ∑ a : Fin d, u (idx (t, a)))
      map_add' := by
        intro u v
        change WithLp.toLp 2 (fun t : LinkJetIndex A s =>
          ∑ a : Fin d, (u (idx (t, a)) + v (idx (t, a)))) =
          WithLp.toLp 2 (fun t : LinkJetIndex A s =>
            (∑ a : Fin d, u (idx (t, a))) + (∑ a : Fin d, v (idx (t, a))))
        simp only [Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (fun t : LinkJetIndex A s =>
          ∑ a : Fin d, c • u (idx (t, a))) =
          WithLp.toLp 2 (fun t : LinkJetIndex A s =>
            c • (∑ a : Fin d, u (idx (t, a))))
        simp only [Finset.smul_sum] }
  have hcoord (u : LinkJetL2 A (s + 2)) (t : LinkJetIndex A s) :
      ‖P u t‖ ^ 2 ≤ (d : ℝ) * ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2 := by
    have htriangle : ‖P u t‖ ≤ ∑ a : Fin d, ‖u (idx (t, a))‖ := by
      change ‖∑ a : Fin d, u (idx (t, a))‖ ≤ _
      exact norm_sum_le _ _
    calc
      ‖P u t‖ ^ 2 ≤ (∑ a : Fin d, ‖u (idx (t, a))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htriangle 2
      _ ≤ (d : ℝ) * ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2 := by
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun _ => (1 : ℝ)) (fun a => ‖u (idx (t, a))‖))
  have hcount (u : LinkJetL2 A (s + 2)) :
      (∑ t : LinkJetIndex A s, ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2) ≤
        ∑ q : LinkJetIndex A (s + 2), ‖u q‖ ^ 2 := by
    calc
      (∑ t : LinkJetIndex A s, ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2) =
          ∑ x : LinkJetIndex A s × Fin d, ‖u (e x)‖ ^ 2 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        rfl
      _ ≤ ∑ q : LinkJetIndex A (s + 2), ‖u q‖ ^ 2 := by
        rw [← Finset.sum_map Finset.univ e (fun q => ‖u q‖ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => sq_nonneg ‖u q‖)
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hbound (u : LinkJetL2 A (s + 2)) :
      ‖P u‖ ≤ Real.sqrt (d : ℝ) * ‖u‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_mul hd]
    apply Real.sqrt_le_sqrt
    calc
      (∑ t : LinkJetIndex A s, ‖P u t‖ ^ 2) ≤
          ∑ t : LinkJetIndex A s, (d : ℝ) * ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2 :=
        Finset.sum_le_sum (fun t _ => hcoord u t)
      _ = (d : ℝ) * ∑ t : LinkJetIndex A s, ∑ a : Fin d, ‖u (idx (t, a))‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ∑ q : LinkJetIndex A (s + 2), ‖u q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hcount u) hd
  refine ⟨P.mkContinuous (Real.sqrt (d : ℝ)) hbound, ?_, ?_⟩
  · intro u t
    rfl
  · exact hbound

end

end Schauder
