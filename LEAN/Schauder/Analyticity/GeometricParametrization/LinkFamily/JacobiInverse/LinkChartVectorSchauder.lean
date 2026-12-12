import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartSpatialDerivative
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.HolderCoefficient

/-! # Compact chart Schauder estimate with a shared scalar principal part -/

namespace Schauder.Analyticity

open Set
open scoped NNReal

noncomputable section

variable {n d : ℕ}

local notation "E" => Vec (n + 1)

/-- The compact interior scalar Schauder estimate applies componentwise when
all ambient components have the same principal coefficient matrix. The lower
jets and the complete Hessian are measured in ambient operator norms. -/
theorem exists_holderOnWith_iteratedFDeriv_two_vec_of_scalar_principal
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0,
      ∀ i j, HolderOnWith L α (fun y => a y i j) (Metric.ball x r))
    (hell : ∀ x ∈ K, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ C : ℝ≥0, ∀ {u : E → Vec d} {N M : ℝ≥0}, ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, ‖u x‖ ≤ N) → (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ N) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N) →
      (∀ S ⊆ Ω, IsCompact S → ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) S) →
      (∀ j : Fin d, HolderOnWith M α (fun x => ∑ i, ∑ k,
        a x i k • fderiv ℝ (fderiv ℝ (fun y => u y j)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) Ω) →
      HolderOnWith (C * (M + N)) α (iteratedFDeriv ℝ 2 u) K := by
  obtain ⟨C, hC⟩ :=
    TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_of_holderOnWith
      hα hα₁ hΩ hK hKΩ ha hell
  refine ⟨(d : ℝ≥0) * C, ?_⟩
  intro u N M hu hN₀ hN₁ hN₂ hH hM
  let P (j : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hP (j : Fin d) : ‖P j‖ ≤ 1 := by
    apply (P j).opNorm_le_bound zero_le_one
    intro v
    rw [one_mul]
    exact PiLp.norm_apply_le v j
  have huAt (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt (hΩ.mem_nhds hx)
  have hcoord (j : Fin d) :
      HolderOnWith (C * (M + N)) α (iteratedFDeriv ℝ 2 (P j ∘ u)) K := by
    refine hC (u := P j ∘ u) (N := N) (M := M)
      ((P j).contDiff.comp_contDiffOn hu) ?_ ?_ ?_ ?_ (hM j)
    · intro x hx
      exact (PiLp.norm_apply_le (u x) j).trans (hN₀ x hx)
    · intro x hx
      rw [(P j).fderiv_comp_left ((huAt x hx).differentiableAt (by norm_num))]
      calc
        _ ≤ ‖P j‖ * ‖fderiv ℝ u x‖ := (P j).opNorm_comp_le _
        _ ≤ (1 : ℝ) * N := mul_le_mul (hP j) (hN₁ x hx) (norm_nonneg _) zero_le_one
        _ = N := one_mul _
    · intro x hx
      rw [(P j).iteratedFDeriv_comp_left (huAt x hx) le_rfl]
      calc
        _ ≤ ‖P j‖ * ‖iteratedFDeriv ℝ 2 u x‖ := (P j).norm_compContinuousMultilinearMap_le _
        _ ≤ (1 : ℝ) * N := mul_le_mul (hP j) (hN₂ x hx) (norm_nonneg _) zero_le_one
        _ = N := one_mul _
    · intro S hS hSc
      obtain ⟨V, hV⟩ := hH S hS hSc
      exact exists_holderOnWith_hessian_linear_comp (P j) (fun x hx => huAt x (hS hx)) hV
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm]
  let T := iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y
  change ‖T‖ ≤ (↑((d : ℝ≥0) * C * (M + N)) : ℝ) * dist x y ^ (α : ℝ)
  apply T.opNorm_le_bound (by positivity)
  intro w
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hproject (j : Fin d) :
      (P j).compContinuousMultilinearMap T =
        iteratedFDeriv ℝ 2 (P j ∘ u) x - iteratedFDeriv ℝ 2 (P j ∘ u) y := by
    rw [(P j).iteratedFDeriv_comp_left (huAt x (hKΩ hx)) le_rfl,
      (P j).iteratedFDeriv_comp_left (huAt y (hKΩ hy)) le_rfl]
    ext
    simp [T]
  calc
    ‖T w‖ = ‖∑ j, b.repr (T w) j • b j‖ := congrArg norm (b.sum_repr _).symm
    _ ≤ ∑ j, ‖b.repr (T w) j • b j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ((↑(C * (M + N)) : ℝ) * dist x y ^ (α : ℝ)) * ∏ i, ‖w i‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one j, mul_one]
      change ‖((P j).compContinuousMultilinearMap T) w‖ ≤ _
      refine (((P j).compContinuousMultilinearMap T).le_opNorm w).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      rw [hproject j, ← dist_eq_norm]
      exact (hcoord j).dist_le hx hy
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast]
      ring

end

end Schauder.Analyticity
