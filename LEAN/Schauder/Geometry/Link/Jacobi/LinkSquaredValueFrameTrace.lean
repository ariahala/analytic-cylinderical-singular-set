import Schauder.Geometry.Link.Jacobi.LinkSquaredValueChartHessian
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The scalar trace of the squared value splits into the first-jet energy
and the pairing with the traced second jet. -/
theorem LinkAtlas.squared_value_chart_trace_eq_frame_energy
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
    let x : Vec l → Γ := A.param i
    let g : Vec l → ℝ := fun q => ‖(u.val (x q)).val‖ ^ 2
    let D : Fin l → (Vec l → ℝ) → Vec l → ℝ := fun a f q =>
      fderiv ℝ f q (EuclideanSpace.single a 1)
    (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b *
      (D a (D b g) p - ∑ c : Fin l, linkChristoffel x p a b c * D c g p)) =
      2 * ((∑ e : Fin d, ‖linkFrameJet x u.val 1 (fun _ => e) p‖ ^ 2) +
        ⟪(u.val (x p)).val, ∑ e : Fin d, linkFrameJet x u.val 2 (fun _ => e) p⟫_ℝ) := by
  intro x g D
  let U : Vec d := (u.val (x p)).val
  let C (a : Fin l) (e : Fin d) := projectedChartCoeff x p a e
  let M (a b : Fin l) := (linkChartMetric x p)⁻¹ a b
  let T (a : Fin l) := linkChartJet x u.val 1 p (fun _ => a)
  let H (a b : Fin l) := linkChartJet x u.val 2 p ![a, b]
  have hg : g = (fun q => ⟪(u.val (x q)).val, (u.val (x q)).val⟫_ℝ) :=
    funext fun q => (real_inner_self_eq_norm_sq ((u.val (x q)).val)).symm
  have hhessian (a b : Fin l) :
      D a (D b g) p - (∑ c : Fin l, linkChristoffel x p a b c * D c g p) =
        2 * (⟪U, H a b⟫_ℝ + ⟪T a, T b⟫_ℝ) := by
    rw [hg]
    calc
      _ = 2 * (⟪H a b, U⟫_ℝ + ⟪T a, T b⟫_ℝ) :=
        A.chart_hessian_sq_norm_smoothNormalSection hsphere u i p hp a b
      _ = _ :=
        congrArg (fun r : ℝ => 2 * (r + ⟪T a, T b⟫_ℝ))
          (real_inner_comm U (H a b))
  -- Reindex chart jets by their one or two coordinate slots.
  let E₁ : Fin l ≃ (Fin 1 → Fin l) :=
    { toFun := fun a _ => a
      invFun := fun I => I 0
      left_inv := fun _ => rfl
      right_inv := by
        intro I
        funext k
        fin_cases k
        rfl }
  let E₂ : (Fin l × Fin l) ≃ (Fin 2 → Fin l) :=
    { toFun := fun ab => ![ab.1, ab.2]
      invFun := fun I => (I 0, I 1)
      left_inv := by
        rintro ⟨a, b⟩
        rfl
      right_inv := by
        intro I
        funext k
        fin_cases k <;> rfl }
  have hframe₁ (e : Fin d) :
      linkFrameJet x u.val 1 (fun _ => e) p = ∑ a : Fin l, C a e • T a := by
    calc
      _ = ∑ a : Fin l,
          (∏ k : Fin 1, C (E₁ a k) e) • linkChartJet x u.val 1 p (E₁ a) :=
        (E₁.sum_comp (fun I => (∏ k : Fin 1, C (I k) e) •
          linkChartJet x u.val 1 p I)).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change (∏ _k : Fin 1, C a e) • T a = C a e • T a
        simp only [Fin.prod_univ_one]
  have hframe₂ (e : Fin d) :
      linkFrameJet x u.val 2 (fun _ => e) p =
        ∑ a : Fin l, ∑ b : Fin l, (C a e * C b e) • H a b := by
    calc
      _ = ∑ ab : Fin l × Fin l,
          (∏ k : Fin 2, C (E₂ ab k) e) • linkChartJet x u.val 2 p (E₂ ab) :=
        (E₂.sum_comp (fun I => (∏ k : Fin 2, C (I k) e) •
          linkChartJet x u.val 2 p I)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        change (∏ k : Fin 2, C ((![a, b] : Fin 2 → Fin l) k) e) • H a b =
          (C a e * C b e) • H a b
        have ha : (![a, b] : Fin 2 → Fin l) 0 = a := rfl
        have hb : (![a, b] : Fin 2 → Fin l) 1 = b := rfl
        simp only [Fin.prod_univ_two, ha, hb]
  have hcontract (K : Fin l → Fin l → ℝ) :
      (∑ e : Fin d, ∑ a : Fin l, ∑ b : Fin l, (C a e * C b e) * K a b) =
        ∑ a : Fin l, ∑ b : Fin l, M a b * K a b := by
    have hcoeff (a b : Fin l) : ∑ e : Fin d, C a e * C b e = M a b :=
      A.sum_projectedChartCoeff_mul hp a b
    calc
      _ = ∑ a : Fin l, ∑ b : Fin l, ∑ e : Fin d, (C a e * C b e) * K a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp_rw [← Finset.sum_mul, hcoeff]
  have hgradient :
      (∑ e : Fin d, ‖linkFrameJet x u.val 1 (fun _ => e) p‖ ^ 2) =
        ∑ a : Fin l, ∑ b : Fin l, M a b * ⟪T a, T b⟫_ℝ := by
    calc
      _ = ∑ e : Fin d, ∑ a : Fin l, ∑ b : Fin l,
          (C a e * C b e) * ⟪T a, T b⟫_ℝ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← real_inner_self_eq_norm_sq, hframe₁ e]
        simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      _ = _ := hcontract (fun a b => ⟪T a, T b⟫_ℝ)
  have htrace :
      ⟪U, ∑ e : Fin d, linkFrameJet x u.val 2 (fun _ => e) p⟫_ℝ =
        ∑ a : Fin l, ∑ b : Fin l, M a b * ⟪U, H a b⟫_ℝ := by
    calc
      _ = ∑ e : Fin d, ∑ a : Fin l, ∑ b : Fin l,
          (C a e * C b e) * ⟪U, H a b⟫_ℝ := by
        simp only [hframe₂, inner_sum, real_inner_smul_right]
      _ = _ := hcontract (fun a b => ⟪U, H a b⟫_ℝ)
  change (∑ a : Fin l, ∑ b : Fin l, M a b *
      (D a (D b g) p - ∑ c : Fin l, linkChristoffel x p a b c * D c g p)) =
    2 * ((∑ e : Fin d, ‖linkFrameJet x u.val 1 (fun _ => e) p‖ ^ 2) +
      ⟪U, ∑ e : Fin d, linkFrameJet x u.val 2 (fun _ => e) p⟫_ℝ)
  rw [hgradient, htrace]
  calc
    _ = ∑ a : Fin l, ∑ b : Fin l,
        2 * (M a b * ⟪T a, T b⟫_ℝ + M a b * ⟪U, H a b⟫_ℝ) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hhessian a b]
      ring
    _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

end

end Schauder
