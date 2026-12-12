import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped InnerProductSpace

/-- The projected first chart jet differentiates the tangent-fiber inner product. -/
theorem hmChartJet_one_inner_product_rule
    (x : Vec 2 → hmSphere) (u v : hmSphere → Vec 3)
    (p : Vec 2) (a : Fin 2)
    (hu : DifferentiableAt ℝ (fun q : Vec 2 => u (x q)) p)
    (hv : DifferentiableAt ℝ (fun q : Vec 2 => v (x q)) p)
    (hut : ⟪u (x p), (x p).val⟫_ℝ = 0)
    (hvt : ⟪v (x p), (x p).val⟫_ℝ = 0) :
    fderiv ℝ (fun q : Vec 2 => ⟪u (x q), v (x q)⟫_ℝ) p
        (EuclideanSpace.single a 1) =
      ⟪hmChartJet x u 1 p (Fin.cons a Fin.elim0), v (x p)⟫_ℝ +
        ⟪u (x p), hmChartJet x v 1 p (Fin.cons a Fin.elim0)⟫_ℝ := by
  have hprod := (HasFDerivAt.inner ℝ hu.hasFDerivAt hv.hasFDerivAt).fderiv
  rw [hprod]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  simp [hmChartJet, hmTangentProjection, chartPartial, hut, hvt,
    real_inner_comm, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right]
  have hvt_radial : ⟪(x p).val, v (x p)⟫_ℝ = 0 := by
    calc
      ⟪(x p).val, v (x p)⟫_ℝ = ⟪v (x p), (x p).val⟫_ℝ :=
        real_inner_comm _ _
      _ = 0 := hvt
  rw [hvt_radial]
  ring

end Schauder
