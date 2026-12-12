import Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth

/-! The shifted angular trace of a smooth tangent section is again a
chartwise smooth tangent section. -/

namespace Schauder

open scoped BigOperators ContDiff InnerProductSpace

private theorem sum_hmTangentFrameJet_two (P : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) {i : Fin P.count} {p : Vec 2} (hp : p ∈ (P.param i).source) :
    (∑ a : Fin 3, hmTangentFrameJet (P.param i) u 2 (fun _ => a) p) =
      ∑ I : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
        hmChartJet (P.param i) u 2 p I := by
  simp only [hmTangentFrameJet, Fin.prod_univ_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [← Finset.sum_smul, P.sum_projectedChartCoeff_mul hp (I 0) (I 1)]

/-- The negative rough trace minus the identity is represented by a single
smooth tangent field on the same atlas. -/
theorem LinkAtlas.exists_hmSmoothAngularTrace (P : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source) :
    ∃ v : hmSphere → Vec 3, (∀ θ, ⟪v θ, θ.val⟫_ℝ = 0) ∧
      (∀ (i : Fin P.count) (m : ℕ),
        ContDiffOn ℝ m (fun p => v ((P.param i) p)) (P.param i).source) ∧
      ∀ i p, p ∈ (P.param i).source → v ((P.param i) p) =
        -(∑ I : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
          hmChartJet (P.param i) u 2 p I) - u ((P.param i) p) := by
  classical
  choose F _ hF using fun a : Fin 3 =>
    P.exists_continuous_hmTangentFrameJet u htan hsmooth 2 (fun _ => a)
  let v (θ : hmSphere) := -(∑ a : Fin 3, F a θ) - u θ
  have hchart (i : Fin P.count) (p : Vec 2) (hp : p ∈ (P.param i).source) :
      v ((P.param i) p) =
        -(∑ I : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
          hmChartJet (P.param i) u 2 p I) - u ((P.param i) p) := by
    simp only [v, hF _ i p hp, sum_hmTangentFrameJet_two P u hp]
  refine ⟨v, ?_, ?_, hchart⟩
  · intro θ
    obtain ⟨i, hi⟩ := P.covers θ
    let p : Vec 2 := (P.param i).symm θ
    have hp : p ∈ (P.param i).source := (P.param i).map_target hi
    have he : (P.param i) p = θ := (P.param i).right_inv hi
    rw [← he, hchart i p hp]
    simp only [inner_sub_left, inner_neg_left, sum_inner, real_inner_smul_left,
      hmChartJet_inner_radial _ u htan, mul_zero, Finset.sum_const_zero, neg_zero, htan, sub_zero]
  · intro i m
    have hterm (I : Fin 2 → Fin 2) : ContDiffOn ℝ m
        (fun p => (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
          hmChartJet (P.param i) u 2 p I) (P.param i).source := by
      have hcoef : ContDiffOn ℝ m
          (fun p => (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1)) (P.param i).source := by
        intro p hp
        exact (P.contDiffAt_chartMetric_inv hp m (I 0) (I 1)).contDiffWithinAt
      exact hcoef.smul (P.contDiffOn_hmChartJet u hsmooth i 2 m I)
    exact ((ContDiffOn.sum fun I _ => hterm I).neg.sub (hsmooth i m)).congr (hchart i)

end Schauder
