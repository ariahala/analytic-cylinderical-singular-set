import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Rebuilding an analytic field of multilinear maps from its basis evaluations. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap ContinuousMultilinearMap
open scoped BoundedContinuousFunction

noncomputable section

variable {X Z F : Type*} [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m j : ℕ}

/-- The basis values of a multilinear field with Euclidean inputs determine
its analyticity in the bounded continuous field norm. -/
theorem exists_analyticOnNhd_boundedMultilinear_of_basis {s : Set Z}
    (M : Z → X → ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin m)) F)
    (h : ∀ a : Fin j → Fin m, ∃ G : Z → X →ᵇ F, AnalyticOnNhd ℝ G s ∧
      ∀ b ∈ s, ∀ x, G b x = M b x (fun k => EuclideanSpace.basisFun (Fin m) ℝ (a k))) :
    ∃ G : Z → X →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin m)) F,
      AnalyticOnNhd ℝ G s ∧ ∀ b ∈ s, ∀ x, G b x = M b x := by
  classical
  choose G hG hEval using h
  let E := EuclideanSpace ℝ (Fin m)
  let C := ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F
  let basis : Module.Basis (Fin m) ℝ E := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let coord (a : Fin j → Fin m) : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
      (fun k => EuclideanSpace.proj (a k))
  let R (a : Fin j → Fin m) : F →L[ℝ] C := ContinuousMultilinearMap.smulRightL ℝ _ F (coord a)
  let L (a : Fin j → Fin m) : (X →ᵇ F) →L[ℝ] (X →ᵇ C) := (R a).compLeftContinuousBounded X
  refine ⟨fun b => ∑ a, L a (G a b), ?_, ?_⟩
  · intro b hb
    apply Finset.analyticAt_fun_sum
    intro a _
    have hL : AnalyticAt ℝ (fun g => L a g) (G a b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ F) (F := X →ᵇ C) (L a) (G a b)
    exact hL.comp (hG a b hb)
  · intro b hb x
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => basis)
    intro a
    have he (u : Fin j → Fin m) (k : Fin j) :
        (EuclideanSpace.proj (u k) : E →L[ℝ] ℝ) (basis (a k)) = if a k = u k then 1 else 0 := by
      simp [basis, EuclideanSpace.basisFun_apply, eq_comm]
    have hcoord (u : Fin j → Fin m) : coord u (fun k => basis (a k)) = if a = u then 1 else 0 := by
      simp only [coord, compContinuousLinearMap_apply, mkPiAlgebra_apply, he]
      split_ifs with hEq
      · simp [hEq]
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hEq
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    have hLift (u : Fin j → Fin m) : (L u (G u b) x) (fun k => basis (a k)) =
        (if a = u then (1 : ℝ) else 0) • G u b x := by
      calc
        _ = coord u (fun k => basis (a k)) • G u b x := rfl
        _ = _ := congrArg (fun c : ℝ => c • G u b x) (hcoord u)
    change ((∑ u, L u (G u b)) x) (fun k => basis (a k)) = M b x (fun k => basis (a k))
    simp only [sum_apply, hLift]
    rw [Finset.sum_eq_single a]
    · simpa [basis] using hEval a b hb x
    · intro u _ hu
      simp [hu.symm]
    · exact fun hn => False.elim (hn (Finset.mem_univ a))

end
end Schauder.Analyticity
