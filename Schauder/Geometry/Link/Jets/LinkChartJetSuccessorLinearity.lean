import Schauder.Geometry.Link.Charts.LinkCharts

namespace Schauder

/-- A linear identity between differentiable order-`j` chart components
propagates through the normal projection and the connection correction. -/
theorem linkChartJet_succ_linear_combination {l d j : ℕ} {Γ : Set (Vec d)}
    (x : Vec l → Γ) (u v w : NormalSection Γ) (a b : ℝ)
    {U : Set (Vec l)} (hU : IsOpen U)
    (hu : ∀ J : Fin j → Fin l,
      DifferentiableOn ℝ (fun p => linkChartJet x u j p J) U)
    (hv : ∀ J : Fin j → Fin l,
      DifferentiableOn ℝ (fun p => linkChartJet x v j p J) U)
    (hw : ∀ p ∈ U, ∀ J : Fin j → Fin l,
      linkChartJet x w j p J = a • linkChartJet x u j p J + b • linkChartJet x v j p J) :
    ∀ p ∈ U, ∀ I : Fin (j + 1) → Fin l,
      linkChartJet x w (j + 1) p I =
        a • linkChartJet x u (j + 1) p I + b • linkChartJet x v (j + 1) p I := by
  intro p hp I
  let J : Fin j → Fin l := fun k => I k.succ
  let D (z : NormalSection Γ) : Vec d :=
    chartPartial (I 0) (fun q => linkChartJet x z j q J) p
  let P := (sphericalNormalFiber Γ (x p)).orthogonalProjectionOnto
  let C (z : NormalSection Γ) : Vec d :=
    ∑ k : Fin j, ∑ c : Fin l,
      linkChristoffel x p (I 0) (J k) c •
        linkChartJet x z j p (Function.update J k c)
  have hmem := hU.mem_nhds hp
  have hEq : Filter.EventuallyEq (nhds p)
      (fun q => linkChartJet x w j q J)
      (fun q => a • linkChartJet x u j q J + b • linkChartJet x v j q J) := by
    filter_upwards [hmem] with q hq
    exact hw q hq J
  have hu' := (hu J p hp).differentiableAt hmem
  have hv' := (hv J p hp).differentiableAt hmem
  have hlinear :=
    (hu'.hasFDerivAt.const_smul a).add (hv'.hasFDerivAt.const_smul b)
  have hw' := hlinear.congr_of_eventuallyEq hEq
  have hD : D w = a • D u + b • D v := by
    simp only [D, chartPartial, hw'.fderiv, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
  have hP : (P (D w)).val = a • (P (D u)).val + b • (P (D v)).val := by
    simp only [hD, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  have hterm (k : Fin j) (c : Fin l) (r : ℝ) :
      r • linkChartJet x w j p (Function.update J k c) =
        a • (r • linkChartJet x u j p (Function.update J k c)) +
          b • (r • linkChartJet x v j p (Function.update J k c)) := by
    rw [hw p hp, smul_add, smul_comm r a, smul_comm r b]
  have hC : C w = a • C u + b • C v := by
    simp only [C, hterm, Finset.sum_add_distrib, Finset.smul_sum]
  change (P (D w)).val - C w =
    a • ((P (D u)).val - C u) + b • ((P (D v)).val - C v)
  simp only [hP, hC, smul_sub, add_sub_add_comm]

end Schauder
