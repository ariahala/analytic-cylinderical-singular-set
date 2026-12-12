import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxPotentialDerivative
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxUnitTimeIncrement
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxColumnGradientSize
import Mathlib.Topology.MetricSpace.Holder

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- The derivative of a separated flux column's unit-time potential is Hölder
on the interior ball, with a constant independent of the target dimension. -/
theorem holderOnWith_fderiv_heatSeparatedFlux_column
    {n : ℕ} (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    {δ : ℝ} (hδ : 0 < δ) (j : Fin n) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (F : Vec n → Vec m) (B : ℝ≥0),
      AEStronglyMeasurable F volume →
      HasCompactSupport F →
      (∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ)) →
      (∀ x ∈ Metric.ball (0 : Vec n) (3 / 4),
        ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x - y‖ < δ}, F y = 0) →
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      let P (x : Vec n) : Vec m :=
        ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
          fderiv ℝ (heatKernel t) (x - y) (e j) • F y
      HolderOnWith (C * B) α (fderiv ℝ P) (Metric.ball (0 : Vec n) (3 / 4)) := by
  have hn : 1 ≤ n := by
    have hj := j.isLt
    omega
  have hα₀' : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα₀
  have hα₁' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  obtain ⟨A, hA⟩ := norm_heatHessian_separatedFlux_unitTime_increment n
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  -- The increment export gives one moment bound uniform in both basis indices.
  let M (_ : Fin n) : ℝ := (A : ℝ) / δ ^ 2
  let K : ℝ≥0 := ⟨∑ k : Fin n, M k,
    Finset.sum_nonneg fun _ _ => div_nonneg A.coe_nonneg (sq_nonneg δ)⟩
  let C : ℝ≥0 := 2 * K
  refine ⟨C, ?_⟩
  intro m F B hF hcompact hB hsep
  let P (x : Vec n) : Vec m :=
    ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
      fderiv ℝ (heatKernel t) (x - y) (e j) • F y
  change HolderOnWith (C * B) α (fderiv ℝ P) (Metric.ball (0 : Vec n) (3 / 4))
  intro y hy x hx
  have hP := hasFDerivAt_heatSeparatedFlux_unitTime_potential
    hn (0 : Vec n) (3 / 4) j hδ hF hcompact hB hsep
  obtain ⟨Lx, hLx, hvalx⟩ := hP x hx
  obtain ⟨Ly, hLy, hvaly⟩ := hP y hy
  have hxD : HasFDerivAt P Lx x := hLx
  have hyD : HasFDerivAt P Ly y := hLy
  let D : Vec n →L[ℝ] Vec m := fderiv ℝ P y - fderiv ℝ P x
  have hcol (k : Fin n) : ‖D (e k)‖ ≤ M k * (B : ℝ) * dist y x := by
    change ‖fderiv ℝ P y (e k) - fderiv ℝ P x (e k)‖ ≤ _
    rw [hyD.fderiv, hxD.fderiv, hvaly k, hvalx k]
    calc
      _ ≤ (A : ℝ) * (B : ℝ) / δ ^ 2 * ‖y - x‖ :=
        hA hδ hF hB hsep k j x y hx hy
      _ = _ := by
        rw [dist_eq_norm]
        dsimp only [M]
        ring
  have hcoord (v : Vec n) (k : Fin n) : ‖e.repr v k‖ ≤ ‖v‖ := by
    rw [e.repr_apply_apply]
    simpa only [e.orthonormal.norm_eq_one k, one_mul] using
      (norm_inner_le_norm (𝕜 := ℝ) (e k) v)
  have hK : 0 ≤ (K : ℝ) * (B : ℝ) := mul_nonneg K.coe_nonneg B.coe_nonneg
  have hop : ‖D‖ ≤ ((K : ℝ) * (B : ℝ)) * dist y x := by
    refine D.opNorm_le_bound (mul_nonneg hK dist_nonneg) fun v => ?_
    have hexpand : D v = ∑ k : Fin n, e.repr v k • D (e k) := by
      calc
        D v = D (∑ k : Fin n, e.repr v k • e k) :=
          congrArg (fun w => D w) (e.sum_repr v).symm
        _ = _ := by simp only [map_sum, map_smul]
    calc
      ‖D v‖ ≤ ∑ k : Fin n, ‖e.repr v k • D (e k)‖ := by
        rw [hexpand]
        exact norm_sum_le _ _
      _ ≤ ∑ k : Fin n, ‖v‖ * (M k * (B : ℝ) * dist y x) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hcoord v k) (hcol k) (norm_nonneg _) (norm_nonneg _)
      _ = (((K : ℝ) * (B : ℝ)) * dist y x) * ‖v‖ := by
        change (∑ k : Fin n, ‖v‖ * (M k * (B : ℝ) * dist y x)) =
          ((∑ k : Fin n, M k) * (B : ℝ) * dist y x) * ‖v‖
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
  have hdiam : dist y x < (3 / 2 : ℝ) := by
    have hx' : dist x (0 : Vec n) < (3 / 4 : ℝ) := hx
    have hy' : dist y (0 : Vec n) < (3 / 4 : ℝ) := hy
    calc
      dist y x ≤ dist y (0 : Vec n) + dist (0 : Vec n) x := dist_triangle _ _ _
      _ < _ := by
        rw [dist_comm (0 : Vec n) x]
        linarith only [hx', hy']
  have hpow : dist y x ≤ 2 * dist y x ^ (α : ℝ) := by
    by_cases hsmall : dist y x ≤ 1
    · by_cases hz : dist y x = 0
      · rw [hz, Real.zero_rpow hα₀'.ne', mul_zero]
      · have hdpos : 0 < dist y x := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
        have hdle : dist y x ≤ dist y x ^ (α : ℝ) := by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_ge hdpos hsmall hα₁')
        linarith only [hdle, Real.rpow_nonneg hdpos.le (α : ℝ)]
    · have hdge : 1 ≤ dist y x := (lt_of_not_ge hsmall).le
      have hge : 1 ≤ dist y x ^ (α : ℝ) := Real.one_le_rpow hdge hα₀'.le
      linarith only [hdiam, hge]
  have hdist :
      dist (fderiv ℝ P y) (fderiv ℝ P x) ≤
        ((C * B : ℝ≥0) : ℝ) * dist y x ^ (α : ℝ) := by
    rw [dist_eq_norm]
    change ‖D‖ ≤ _
    calc
      _ ≤ ((K : ℝ) * (B : ℝ)) * dist y x := hop
      _ ≤ ((K : ℝ) * (B : ℝ)) * (2 * dist y x ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hK
      _ = _ := by
        change ((K : ℝ) * (B : ℝ)) * (2 * dist y x ^ (α : ℝ)) =
          (2 * (K : ℝ) * (B : ℝ)) * dist y x ^ (α : ℝ)
        ring
  change edist (fderiv ℝ P y) (fderiv ℝ P x) ≤
    ((C * B : ℝ≥0) : ℝ≥0∞) * edist y x ^ (α : ℝ)
  simp only [edist_dist]
  calc
    _ ≤ ENNReal.ofReal (((C * B : ℝ≥0) : ℝ) * dist y x ^ (α : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdist
    _ = _ := by
      rw [ENNReal.ofReal_mul (C * B).coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα₀'.le]

end Schauder
