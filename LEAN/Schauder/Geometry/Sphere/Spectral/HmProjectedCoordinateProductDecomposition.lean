import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- Pointwise algebra for a scalar value, gradient and trace-free Hessian with the homogeneous radial identities. -/
theorem hm_projected_coordinate_product_decomposition
    (θ : hmSphere) (c g : Vec 3) (H : Vec 3 →ₗ[ℝ] Vec 3) (m a : ℝ)
    (hSymm : ∀ u v : Vec 3, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hTrace : (∑ i : Fin 3, (H (EuclideanSpace.single i 1)) i) = 0)
    (hRadial₁ : ⟪g, θ.val⟫_ℝ = m * a)
    (hRadial₂ : H θ.val = (m - 1) • g) :
    let cross : Vec 3 → Vec 3 → Vec 3 := fun u v =>
      WithLp.toLp 2 (![u 1 * v 2 - u 2 * v 1,
        u 2 * v 0 - u 0 * v 2,
        u 0 * v 1 - u 1 * v 0] : Fin 3 → ℝ)
    (m * (m + 1)) • hmTangentProjection θ (a • c) =
      m • hmTangentProjection θ (a • c + ⟪c, θ.val⟫_ℝ • g) -
        cross θ.val (cross g c + H (cross c θ.val)) -
        hmTangentProjection θ (H c) := by
  intro cross
  have hvec {u v : Vec 3} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1)
      (h₂ : u 2 = v 2) : u = v := by
    have h : WithLp.ofLp u = WithLp.ofLp v := by
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    exact congrArg (WithLp.toLp 2) h
  have hadd (u v : Vec 3) (i : Fin 3) : (u + v) i = u i + v i := rfl
  have hsub (u v : Vec 3) (i : Fin 3) : (u - v) i = u i - v i := rfl
  have hneg (u : Vec 3) (i : Fin 3) : (-u) i = -(u i) := rfl
  have hsmul (b : ℝ) (u : Vec 3) (i : Fin 3) : (b • u) i = b * u i := rfl
  have hinner (u v : Vec 3) :
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    change (∑ i : Fin 3, ⟪u i, v i⟫_ℝ) = _
    simp only [Fin.sum_univ_three, Real.inner_apply] <;> ring
  have hcross₀ (u v : Vec 3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hcross₁ (u v : Vec 3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hcross₂ (u v : Vec 3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

  let e (i : Fin 3) : Vec 3 := EuclideanSpace.single i 1
  have he (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
    change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
    by_cases h : j = i
    · subst j
      simp only [Pi.single_apply, if_true]
    · simp only [Pi.single_apply, h, Ne.symm h, if_false]
  have hexpand (u : Vec 3) : u = u 0 • e 0 + u 1 • e 1 + u 2 • e 2 := by
    apply hvec <;> norm_num [hadd, hsmul, he]
  have hentry (u : Vec 3) (i : Fin 3) :
      H u i = u 0 * H (e 0) i + u 1 * H (e 1) i + u 2 * H (e 2) i := by
    calc
      H u i = H (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) i :=
        congrArg (fun w : Vec 3 => H w i) (hexpand u)
      _ = _ := by simp only [map_add, map_smul, hadd, hsmul]
  have hs₀₁ : H (e 1) 0 = H (e 0) 1 := by
    simpa [hinner, he] using hSymm (e 1) (e 0)
  have hs₀₂ : H (e 2) 0 = H (e 0) 2 := by
    simpa [hinner, he] using hSymm (e 2) (e 0)
  have hs₁₂ : H (e 2) 1 = H (e 1) 2 := by
    simpa [hinner, he] using hSymm (e 2) (e 1)
  have hdiag : H (e 2) 2 = -(H (e 0) 0 + H (e 1) 1) := by
    change (∑ i : Fin 3, H (e i) i) = 0 at hTrace
    rw [Fin.sum_univ_three] at hTrace
    linarith only [hTrace]
  have hcross_map (u v : Vec 3) :
      H (cross u v) = -cross (H u) v - cross u (H v) := by
    apply hvec <;>
      simp only [hsub, hneg, hcross₀, hcross₁, hcross₂, hentry (cross u v),
        hentry u, hentry v, hs₀₁, hs₀₂, hs₁₂, hdiag] <;> ring

  have hcross_add (u v w : Vec 3) :
      cross u (v + w) = cross u v + cross u w := by
    apply hvec <;> simp only [hcross₀, hcross₁, hcross₂, hadd] <;> ring
  have hcross_sub (u v w : Vec 3) :
      cross u (v - w) = cross u v - cross u w := by
    apply hvec <;> simp only [hcross₀, hcross₁, hcross₂, hsub] <;> ring
  have hcross_neg (u v : Vec 3) : cross u (-v) = -cross u v := by
    apply hvec <;> simp only [hcross₀, hcross₁, hcross₂, hneg] <;> ring
  have hcross_smul (u : Vec 3) (b : ℝ) (v : Vec 3) :
      cross u (b • v) = b • cross u v := by
    apply hvec <;> simp only [hcross₀, hcross₁, hcross₂, hsmul] <;> ring
  have htriple (u v w : Vec 3) :
      cross u (cross v w) = ⟪w, u⟫_ℝ • v - ⟪v, u⟫_ℝ • w := by
    apply hvec <;>
      simp only [hcross₀, hcross₁, hcross₂, hinner, hsub, hsmul] <;> ring

  have hunit : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    have hnorm : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp hθ
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hmiddle :
      cross θ.val (cross g c + H (cross c θ.val)) =
        m • (⟪c, θ.val⟫_ℝ • g - ⟪g, θ.val⟫_ℝ • c) -
          hmTangentProjection θ (H c) := by
    rw [hcross_add, hcross_map c θ.val, hcross_sub, hcross_neg, hRadial₂,
      hcross_smul c, hcross_smul θ.val, htriple θ.val g c,
      htriple θ.val (H c) θ.val, htriple θ.val c g, hmTangentProjection, hunit]
    apply hvec <;> simp only [hadd, hsub, hneg, hsmul, one_mul] <;> ring
  rw [hmiddle]
  apply hvec <;>
    simp only [hmTangentProjection, inner_add_left, real_inner_smul_left, hRadial₁,
      hadd, hsub, hsmul] <;> ring

end

end Schauder
