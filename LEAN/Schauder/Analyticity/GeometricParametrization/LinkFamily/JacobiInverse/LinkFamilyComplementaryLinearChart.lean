import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientData
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartCoefficients

/-! # The unweighted scalar chart equation for the shifted Jacobi operator -/

namespace Schauder.Analyticity

open scoped BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Move the first- and zeroth-order terms of the shifted Jacobi equation
into its datum. The principal coefficients that remain are the inverse
metric of the reference chart. -/
def shiftedJacobiPrincipalChartForcing (A : LinkAtlas l Γ) (i : Fin A.count) (shift : ℝ)
    (u f : Vec l → Vec d) (p : Vec l) : Vec d :=
  f p - ((∑ c, linkJacobiChartFirstCoefficient A i c p (chartPartial c u p)) +
    linkJacobiChartZeroCoefficient A i p (u p) + shift • u p)

/-- For smooth normal sections satisfying the shifted Jacobi equation,
each ambient component is governed by the unweighted scalar inverse-metric
principal part. The right-hand side includes the coupled lower-order terms. -/
theorem shiftedJacobi_scalar_chart_equation (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (U F : SmoothNormalSection A)
    (hEquation : ∀ (i : Fin A.count) (p : (A.param i).source),
      linkJacobiAt A U i p + shift • (U.val (A.param i p.val)).val =
        (F.val (A.param i p.val)).val)
    (i : Fin A.count) (p : (A.param i).source) (j : Fin d) :
    let u (x : Vec l) := (U.val (A.param i x)).val
    let f (x : Vec l) := (F.val (A.param i x)).val
    let z (x : Vec l) := u x j
    (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric (A.param i) p.val)⁻¹ a b •
      fderiv ℝ (fderiv ℝ z) p.val (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
      shiftedJacobiPrincipalChartForcing A i shift u f p.val j := by
  intro u f z
  let g := (linkChartMetric (A.param i) p.val)⁻¹
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hu : ContDiffOn ℝ 2 u (A.param i).source := U.property i 2
  have hz : ContDiffAt ℝ 2 (fun x => L (u x)) p.val :=
    (L.contDiff.comp_contDiffOn hu).contDiffAt ((A.param i).open_source.mem_nhds p.property)
  have hessian (a b : Fin l) :
      fderiv ℝ (fderiv ℝ (fun x => L (u x))) p.val
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      L (chartPartial a (chartPartial b u) p.val) := by
    have hb := hz.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b (1 : ℝ))
    have he := congrArg (fun D : Vec l →L[ℝ] ℝ => D (EuclideanSpace.single a 1)) hb.fderiv
    exact he.symm.trans (chartPartial_chartPartial_comp_linearFunctional
      (A.param i).open_source hu L p.property a b)
  have h := hEquation i p
  rw [A.linkJacobiAt_eq_chart_differential_operator hsphere U i p] at h
  change (∑ I : Fin 2 → Fin l, g (I 0) (I 1) •
    chartPartial (I 0) (chartPartial (I 1) u) p.val) +
    (∑ c, linkJacobiChartFirstCoefficient A i c p.val (chartPartial c u p.val)) +
    linkJacobiChartZeroCoefficient A i p.val (u p.val) + shift • u p.val = f p.val at h
  have hIndices :
      (∑ I : Fin 2 → Fin l, g (I 0) (I 1) • chartPartial (I 0) (chartPartial (I 1) u) p.val) =
        ∑ a : Fin l, ∑ b : Fin l, g a b • chartPartial a (chartPartial b u) p.val := by
    let E (ab : Fin l × Fin l) := g ab.1 ab.2 • chartPartial ab.1 (chartPartial ab.2 u) p.val
    change (∑ I : Fin 2 → Fin l, E (I 0, I 1)) = _
    exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm E
      (fun I => E (I 0, I 1)) (fun ⟨a, b⟩ => rfl)).symm.trans (Fintype.sum_prod_type E)
  have hPrincipal : (∑ a : Fin l, ∑ b : Fin l, g a b • chartPartial a (chartPartial b u) p.val) =
      shiftedJacobiPrincipalChartForcing A i shift u f p.val := by
    rw [← hIndices, shiftedJacobiPrincipalChartForcing]
    apply eq_sub_of_add_eq
    simpa only [add_assoc] using h
  change (∑ a : Fin l, ∑ b : Fin l, g a b • fderiv ℝ (fderiv ℝ (fun x => L (u x))) p.val
    (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
      L (shiftedJacobiPrincipalChartForcing A i shift u f p.val)
  rw [← hPrincipal]
  simp only [map_sum, map_smul, hessian]

end

end Schauder.Analyticity
