import Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry
import Schauder.Geometry.Sphere.Jacobi.HmAngularFullChartGraph

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

/-- Order-zero values of high tangent graph eigenvectors with distinct eigenvalues are orthogonal. -/
theorem inner_hm_value_eq_zero_of_distinct_graph_eigenvalues
    (P : LinkAtlas 2 hmSphere) {u w : HmSobolev P 2}
    {v z : HmSobolev P 0} {mu ν : ℝ} (hne : mu ≠ ν)
    (hu : hmLowerJet P (Nat.zero_le 2) u.val = v.val)
    (hw : hmLowerJet P (Nat.zero_le 2) w.val = z.val)
    (hmu : has_hm_angular_image P (s := 0) u (mu • v))
    (hν : has_hm_angular_image P (s := 0) w (ν • z)) :
    ⟪v.val, z.val⟫_ℝ = 0 := by
  obtain ⟨T, hT, hsym⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let tangent (x : HmSobolev P 2) : ↥(hmTangentSobolevSubspace P 2) :=
    ⟨x.val, x.property.1⟩
  have htrace (x : HmSobolev P 2) (y : HmSobolev P 0)
      (hxy : has_hm_angular_image P (s := 0) x y) :
      T (tangent x) = y.val := by
    have hchart := (has_hm_angular_image_iff_ae_full_chart P x y).mp hxy
    apply PiLp.ext
    rintro ⟨j, i, a⟩
    have hj : j = (0 : Fin (0 + 1)) := by
      apply Fin.ext
      have hjlt := j.isLt
      omega
    subst j
    have ha : a = (Fin.elim0 : Fin 0 → Fin 3) := by
      funext k
      exact Fin.elim0 k
    subst a
    apply Lp.ext
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (hmJetComponent P (s := 0) (T (tangent x)) 0 (Nat.zero_le 0) i Fin.elim0) p =
        (hmJetComponent P (s := 0) y.val 0 (Nat.zero_le 0) i Fin.elim0) p
    filter_upwards [hT (tangent x) i, hchart i] with p htraceAt hgraphAt
    exact htraceAt.trans hgraphAt.symm
  have hpair := hsym (tangent u) (tangent w)
  change
    ⟪T (tangent u), hmLowerJet P (Nat.zero_le 2) w.val⟫_ℝ =
      ⟪hmLowerJet P (Nat.zero_le 2) u.val, T (tangent w)⟫_ℝ at hpair
  rw [hu, hw, htrace u (mu • v) hmu, htrace w (ν • z) hν] at hpair
  change ⟪mu • v.val, z.val⟫_ℝ = ⟪v.val, ν • z.val⟫_ℝ at hpair
  simp only [real_inner_smul_left, real_inner_smul_right] at hpair
  have hmul : (mu - ν) * ⟪v.val, z.val⟫_ℝ = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr hpair
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

end Schauder
