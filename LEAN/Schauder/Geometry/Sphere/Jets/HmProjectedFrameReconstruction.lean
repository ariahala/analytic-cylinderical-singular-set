import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The sum of the rank-one operators of the projected ambient frame is the tangent projection. -/
theorem sum_inner_hmTangentProjection_single_smul
    (θ : hmSphere) (v : Vec 3) :
    (∑ a : Fin 3,
      ⟪hmTangentProjection θ (EuclideanSpace.single a 1 : Vec 3), v⟫_ℝ •
        hmTangentProjection θ (EuclideanSpace.single a 1 : Vec 3)) =
      hmTangentProjection θ v := by
  have hnorm : ‖θ.val‖ = 1 := by
    simpa [hmSphere, dist_eq_norm] using θ.property
  have hθ : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  let P : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro x y
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c x
        change hmTangentProjection θ (c • x) = c • hmTangentProjection θ x
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hself (x y : Vec 3) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    simp [P, hmTangentProjection, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, real_inner_comm, mul_comm]
  have horth (x : Vec 3) : ⟪P x, θ.val⟫_ℝ = 0 := by
    change ⟪hmTangentProjection θ x, θ.val⟫_ℝ = 0
    simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left, hθ,
      mul_one, sub_self]
  have hidem (x : Vec 3) : P (P x) = P x := by
    change P x - ⟪P x, θ.val⟫_ℝ • θ.val = P x
    rw [horth]
    simp
  have hcoord (w : Vec 3) :
      (∑ a : Fin 3, ⟪(EuclideanSpace.single a 1 : Vec 3), w⟫_ℝ •
        (EuclideanSpace.single a 1 : Vec 3)) = w := by
    have hleftzero (w : ℝ) : ⟪(0 : ℝ), w⟫_ℝ = 0 := by
      calc
        ⟪(0 : ℝ), w⟫_ℝ = ⟪w - w, w⟫_ℝ :=
          congrArg (fun x : ℝ => ⟪x, w⟫_ℝ) (sub_self w).symm
        _ = ⟪w, w⟫_ℝ - ⟪w, w⟫_ℝ := inner_sub_left w w w
        _ = 0 := sub_self (⟪w, w⟫_ℝ)
    have hpair (a : Fin 3) :
        ⟪(EuclideanSpace.single a 1 : Vec 3), w⟫_ℝ = w a := by
      change (∑ j : Fin 3, ⟪(Pi.single a 1 : Fin 3 → ℝ) j, w j⟫_ℝ) = w a
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja
        rw [Pi.single_eq_of_ne hja, hleftzero]
      · simp
    ext i
    let eval : Vec 3 →ₗ[ℝ] ℝ :=
      { toFun := fun x => x i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    change eval (∑ a : Fin 3, ⟪(EuclideanSpace.single a 1 : Vec 3), w⟫_ℝ •
      (EuclideanSpace.single a 1 : Vec 3)) = eval w
    rw [map_sum]
    simp only [hpair]
    change (∑ a : Fin 3, w a * (Pi.single a 1 : Fin 3 → ℝ) i) = w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      rw [Pi.single_eq_of_ne (Ne.symm hai), mul_zero]
    · simp
  calc
    (∑ a : Fin 3,
        ⟪P (EuclideanSpace.single a 1 : Vec 3), v⟫_ℝ •
          P (EuclideanSpace.single a 1 : Vec 3)) =
        ∑ a : Fin 3,
          ⟪(EuclideanSpace.single a 1 : Vec 3), P v⟫_ℝ •
            P (EuclideanSpace.single a 1 : Vec 3) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hself]
    _ = P (∑ a : Fin 3,
          ⟪(EuclideanSpace.single a 1 : Vec 3), P v⟫_ℝ •
            (EuclideanSpace.single a 1 : Vec 3)) := by
      simp only [map_sum, map_smul]
    _ = P (P v) := by rw [hcoord]
    _ = P v := hidem v

end

end Schauder
