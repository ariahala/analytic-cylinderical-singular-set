import TauCeti.Analysis.MvPolynomial.Sphere
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Schauder

/-- Restrictions of homogeneous harmonic polynomials have dense linear span
in the continuous real-valued functions on the unit two-sphere. -/
theorem dense_harmonic_sphere_restrictions :
    Dense (((⨆ d : ℕ, LinearMap.range (MvPolynomial.harmonicSphereRestriction (Fin 3) d)) :
      Submodule ℝ (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))) :
      Set (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))) := by
  let S : Submodule ℝ
      (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :=
    ⨆ d : ℕ, LinearMap.range (MvPolynomial.harmonicSphereRestriction (Fin 3) d)
  let A : Subalgebra ℝ
      (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :=
    MvPolynomial.sphereEval.range
  have hhom (d : ℕ) (p : MvPolynomial (Fin 3) ℝ)
      (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d) :
      MvPolynomial.sphereEval p ∈ S := by
    let T : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
      S.comap (MvPolynomial.sphereEval (σ := Fin 3)).toLinearMap
    have hle : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ d ≤ T := by
      rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
      refine iSup_le fun k => iSup_le fun hk => ?_
      rw [Submodule.map_le_iff_le_comap]
      intro h hh
      change MvPolynomial.sphereEval
          ((MvPolynomial.normSq (Fin 3) ℝ ^ k) * h) ∈ S
      have hsphere : MvPolynomial.sphereEval
          ((MvPolynomial.normSq (Fin 3) ℝ ^ k) * h) =
            MvPolynomial.sphereEval h := by
        simp only [map_mul, map_pow, MvPolynomial.sphereEval_normSq, one_pow, one_mul]
      rw [hsphere]
      have hleS :
          LinearMap.range (MvPolynomial.harmonicSphereRestriction (Fin 3) (d - 2 * k)) ≤ S :=
        le_iSup (fun j : ℕ ↦ LinearMap.range (MvPolynomial.harmonicSphereRestriction (Fin 3) j))
          (d - 2 * k)
      exact hleS ⟨⟨h, hh⟩, MvPolynomial.harmonicSphereRestriction_coe _ _⟩
    change MvPolynomial.sphereEval p ∈ S
    exact hle hp
  have hpoly (p : MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.sphereEval p ∈ S := by
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    apply Submodule.sum_mem
    intro d hd
    exact hhom d _ (MvPolynomial.homogeneousComponent_mem d p)
  have hA : (A : Set
      (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))) ⊆ S := by
    rintro f ⟨p, rfl⟩
    exact hpoly p
  have hsep : A.SeparatesPoints := by
    unfold Subalgebra.SeparatesPoints
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x.val i ≠ y.val i := by
      by_contra! h
      apply hxy
      apply Subtype.ext
      ext i
      exact h i
    let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X i
    have hp : MvPolynomial.sphereEval p ∈ A := ⟨p, rfl⟩
    refine ⟨⇑(MvPolynomial.sphereEval p), ⟨MvPolynomial.sphereEval p, hp, rfl⟩, ?_⟩
    simpa only [p, MvPolynomial.sphereEval_apply, MvPolynomial.eval_X] using hi
  have hclosure : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hAdense : Dense (A : Set
      (C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))) := by
    intro f
    simp [← Subalgebra.topologicalClosure_coe, hclosure]
  exact hAdense.mono hA

end Schauder
