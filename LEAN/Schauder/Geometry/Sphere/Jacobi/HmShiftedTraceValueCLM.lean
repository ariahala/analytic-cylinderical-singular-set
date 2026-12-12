import Schauder.Geometry.Sphere.Jacobi.HmAngularFullChartGraph
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open scoped BigOperators

/-- The negative second-jet trace minus the value, as an ambient value-jet map. -/
theorem LinkAtlas.exists_hmShiftedTraceValueCLM (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    ∃ T : LinkJetL2 P (s + 2) →L[ℝ] LinkJetL2 P 0,
      ∀ (u : LinkJetL2 P (s + 2)) (t : LinkJetIndex P 0),
        (T u) t =
          -(∑ a : Fin 3, hmJetComponent P u 2 (by omega) t.2.1 (fun _ => a)) -
            hmJetComponent P u 0 (Nat.zero_le _) t.2.1 Fin.elim0 := by
  let j₂ (t : LinkJetIndex P 0) (a : Fin 3) : LinkJetIndex P (s + 2) :=
    ⟨⟨2, by omega⟩, (t.2.1, fun _ => a)⟩
  let j₀ (t : LinkJetIndex P 0) : LinkJetIndex P (s + 2) :=
    ⟨⟨0, by omega⟩, (t.2.1, Fin.elim0)⟩
  let F := fun (u : LinkJetL2 P (s + 2)) (t : LinkJetIndex P 0) =>
    -(∑ a : Fin 3, u (j₂ t a)) - u (j₀ t)
  have hadd (u v : LinkJetL2 P (s + 2)) (j : LinkJetIndex P (s + 2)) :
      (u + v) j = u j + v j := rfl
  have hsmul (c : ℝ) (u : LinkJetL2 P (s + 2)) (j : LinkJetIndex P (s + 2)) :
      (c • u) j = c • u j := rfl
  let L : LinkJetL2 P (s + 2) →ₗ[ℝ] LinkJetL2 P 0 :=
    { toFun := fun u => WithLp.toLp 2 (F u)
      map_add' := by
        intro u v
        ext1 t
        change F (u + v) t = F u t + F v t
        dsimp only [F]
        simp only [hadd, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c u
        ext1 t
        change F (c • u) t = c • F u t
        dsimp only [F]
        simp only [hsmul, smul_sub, smul_neg, Finset.smul_sum] }
  have hcoord (u : LinkJetL2 P (s + 2)) (j : LinkJetIndex P (s + 2)) :
      ‖u j‖ ≤ ‖u‖ := by
    rw [PiLp.norm_eq_of_L2]
    calc
      ‖u j‖ = Real.sqrt (‖u j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ k : LinkJetIndex P (s + 2), ‖u k‖ ^ 2) :=
        Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun k _ => sq_nonneg ‖u k‖) (Finset.mem_univ j))
  have hF (u : LinkJetL2 P (s + 2)) (t : LinkJetIndex P 0) :
      ‖F u t‖ ≤ 4 * ‖u‖ := by
    have hsum : ‖∑ a : Fin 3, u (j₂ t a)‖ ≤ 3 * ‖u‖ := calc
      ‖∑ a : Fin 3, u (j₂ t a)‖ ≤ ∑ a : Fin 3, ‖u (j₂ t a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, ‖u‖ := Finset.sum_le_sum fun a _ => hcoord u (j₂ t a)
      _ = 3 * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
    change ‖-(∑ a : Fin 3, u (j₂ t a)) - u (j₀ t)‖ ≤ 4 * ‖u‖
    calc
      _ ≤ ‖-(∑ a : Fin 3, u (j₂ t a))‖ + ‖u (j₀ t)‖ := norm_sub_le _ _
      _ ≤ 3 * ‖u‖ + ‖u‖ := by
        rw [norm_neg]
        exact add_le_add hsum (hcoord u (j₀ t))
      _ = _ := by ring
  refine ⟨L.mkContinuous (Real.sqrt (Fintype.card (LinkJetIndex P 0) : ℝ) * 4) ?_, ?_⟩
  · intro u
    rw [PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ t : LinkJetIndex P 0, ‖F u t‖ ^ 2) ≤ _
    calc
      _ ≤ Real.sqrt (∑ _t : LinkJetIndex P 0, (4 * ‖u‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hF u t) 2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (show 0 ≤ 4 * ‖u‖ by positivity)]
        ring
  · intro u t
    rfl

end Schauder
