import Schauder.Geometry.Link.Charts.LinkCompactInverseMetricEllipticity
import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity

/-! Ellipticity of the scalar principal symbol in the normal Jacobi chart system. -/

namespace Schauder

open TauCeti Set
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem weighted_jacobi_principal_symbol_ne_zero
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l)) (hc : IsCompact K)
    (hK : K ⊆ (A.param i).source) (x : Vec l) (hx : x ∈ K)
    (a : (Fin 2 → Fin l) → Vec l → ℝ)
    (ha : ∀ I, a I x = Real.sqrt (linkChartMetric (A.param i) x).det *
      (linkChartMetric (A.param i) x)⁻¹ (I 0) (I 1))
    (ξ : Vec l) (hξ : ξ ≠ 0) :
    constCoeffPrincipalSymbol Finset.univ (fun I => (a I x : ℂ))
      (fun (I : Fin 2 → Fin l) j => EuclideanSpace.single (I j) 1) 2 ξ ≠ 0 := by
  obtain ⟨c, hc', hlower⟩ := A.exists_pos_le_inverse_chartMetric_on_compact i hc hK
  let D := Real.sqrt (linkChartMetric (A.param i) x).det
  let G := (linkChartMetric (A.param i) x)⁻¹
  have hD : 0 < D := Real.sqrt_pos.mpr (A.posDef_chartMetric (hK hx)).det_pos
  have hpos : 0 < ∑ a : Fin l, ∑ b : Fin l, ξ a * G a b * ξ b :=
    (mul_pos hc' (pow_pos (norm_pos_iff.mpr hξ) _)).trans_le (hlower x hx ξ)
  have hp : constCoeffPrincipalSymbol Finset.univ (fun I => (a I x : ℂ))
      (fun (I : Fin 2 → Fin l) j => EuclideanSpace.single (I j) 1) 2 ξ =
      ((D * ∑ a : Fin l, ∑ b : Fin l, ξ a * G a b * ξ b : ℝ) : ℂ) := by
    rw [constCoeffPrincipalSymbol_def]
    simp only [Finset.filter_true, Fin.prod_univ_two,
      EuclideanSpace.inner_single_left, map_one, one_mul, ha]
    calc
      _ = ∑ I : Fin 2 → Fin l, ((D * (ξ (I 0) * G (I 0) (I 1) * ξ (I 1)) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        push_cast
        dsimp only [D, G]
        ring
      _ = _ := by
        rw [← Complex.ofReal_sum, ← Finset.mul_sum]
        congr 2
        calc
          _ = ∑ p : Fin l × Fin l, ξ p.1 * G p.1 p.2 * ξ p.2 :=
            Fintype.sum_equiv (finTwoArrowEquiv (Fin l)) _ _ fun _ => rfl
          _ = _ := Fintype.sum_prod_type _
  rw [hp]
  exact_mod_cast (mul_pos hD hpos).ne'

end Schauder
