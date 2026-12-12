import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighAngularHessian
import Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection
import Schauder.Geometry.Link.Jets.LinkFirstFrameJetDescent

/-! # Green identity for the actual angular Gram Hessian -/

namespace Schauder.Analyticity

open MeasureTheory
open scoped InnerProductSpace

open private sum_chartCellIntegral_eq_integral integrable_continuous_link from
  Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

open private integrableOn_weighted_chartPullback from Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1800000 in
/-- Integrating the actual second derivative of angular relative area against
the reference Riemannian density gives the pairing with the negative link
Jacobi operator. The representative on the right is the smooth section
obtained from the zero-shift Jacobi construction. -/
theorem integral_modelAngularNormalArea_hessian (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (u : SmoothNormalSection A) :
    let hs : ∀ θ : Γ, ‖θ.val‖ = 1 := fun θ => by
      simpa only [Metric.mem_sphere,dist_zero_right] using hmin.2.1 θ.property
    let J := (A.exists_shiftedJacobi_smoothSection hs 0 u).choose
    (∑ i : Fin A.count, ∫ x in A.integrationCell i,
      let U := fun y => (u.val (A.param i y)).val
      let area (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun a =>
        linkChartVector (A.param i) a x+t • chartPartial a U x)).det /
          Real.sqrt (linkChartMetric (A.param i) x).det
      Real.sqrt (linkChartMetric (A.param i) x).det * deriv (deriv area) 0
      ∂(volume : Measure (Vec l))) =
      ∫ θ, ⟪(u.val θ).val,(J.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  classical
  intro hs J
  let _ := A.chartedSpace
  let U (θ : Γ) := (u.val θ).val
  let E (θ : Γ) := ⟪U θ,(J.val θ).val⟫_ℝ
  choose N hN hNc using fun a : Fin d => A.exists_continuous_linkFrameJet_one hs u a
  choose B hB hBc using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hs a b
  let C (θ : Γ) := ∑ a : Fin d, ‖N a θ‖^2
  let V (θ : Γ) := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b θ,U θ⟫_ℝ^2
  have hu : Continuous U := (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hE : Continuous E := hu.inner (SmoothNormalSection.contMDiff_ambient A J).continuous
  have hC : Continuous C := continuous_finsetSum _ fun a _ => (hN a).norm.pow 2
  have hV : Continuous V := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ((hB a b).inner hu).pow 2
  have hj (i : Fin A.count) (q : (A.param i).source) :
      (J.val (A.param i q.val)).val = -linkJacobiAt A u i q := by
    simpa only [J,zero_smul,zero_sub] using (A.exists_shiftedJacobi_smoothSection hs 0 u).choose_spec i q
  have hgrad : ∫ θ, C θ ∂A.riemannianVolume =
      ∫ θ, (E θ + V θ) ∂A.riemannianVolume := by
    rw [← sum_chartCellIntegral_eq_integral A (integrable_continuous_link A hC),
      ← sum_chartCellIntegral_eq_integral A (f := fun θ => E θ+V θ) (integrable_continuous_link A (hE.add hV))]
    calc
      _ = ∑ i : Fin A.count, ∫ p in A.integrationCell i,
          Real.sqrt (linkChartMetric (A.param i) p).det *
            (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖^2)
          ∂(volume : Measure (Vec l)) := by
        refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx => ?_
        simp only [C,hNc _ i x hx.1]
      _ = _ := by
        refine (A.integral_linkJacobiAt_rough_energy hs u).trans ?_
        refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx => ?_
        let q : (A.param i).source := ⟨x,hx.1⟩
        rw [dite_eq_left hx.1]
        have hcur (a b : Fin d) : B a b (A.param i x) = linkSecondFormFrame A i q a b := hBc a b i q
        have hJ : (J.val (A.param i x)).val = -linkJacobiAt A u i q := hj i q
        simp only [E,V,hcur,hJ,inner_neg_right,U]
        rfl
  have hcell (i : Fin A.count) (x : Vec l) (hx : x ∈ A.integrationCell i) :
      let f := fun y => (u.val (A.param i y)).val
      let area (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun a =>
        linkChartVector (A.param i) a x + t • chartPartial a f x)).det /
          Real.sqrt (linkChartMetric (A.param i) x).det
      deriv (deriv area) 0 = C (A.param i x) - V (A.param i x) := by
    intro f area
    let q : (A.param i).source := ⟨x,hx.1⟩
    have h := (hasDerivAt_deriv_modelAngularNormalArea A hmin u i q).deriv
    rw [modelHigh_covariantGram_trace_eq_frame A u i q] at h
    have hcur (a b : Fin d) : B a b (A.param i x) = linkSecondFormFrame A i q a b := hBc a b i q
    simpa only [C,V,U,hNc _ i x hx.1,hcur,area,f,q] using h
  calc
    _ = ∑ i : Fin A.count, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det *
          (C (A.param i x) - V (A.param i x)) ∂(volume : Measure (Vec l)) := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx => ?_
      exact congrArg (fun z => Real.sqrt (linkChartMetric (A.param i) x).det * z) (hcell i x hx)
    _ = ∫ θ, (C θ - V θ) ∂A.riemannianVolume :=
      sum_chartCellIntegral_eq_integral A (integrable_continuous_link A (hC.sub hV))
    _ = _ := by
      change (∫ θ, C θ - V θ ∂A.riemannianVolume) = ∫ θ, E θ ∂A.riemannianVolume
      rw [integral_sub (integrable_continuous_link A hC) (integrable_continuous_link A hV),
        hgrad,integral_add (integrable_continuous_link A hE) (integrable_continuous_link A hV),
        add_sub_cancel_right]

/-- The weighted second derivative of relative angular area is integrable on
each integration cell. -/
theorem integrableOn_modelAngularNormalArea_hessian (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (u : SmoothNormalSection A) (i : Fin A.count) :
    IntegrableOn (fun x =>
      let U := fun y => (u.val (A.param i y)).val
      let area (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun a =>
        linkChartVector (A.param i) a x+t • chartPartial a U x)).det /
          Real.sqrt (linkChartMetric (A.param i) x).det
      Real.sqrt (linkChartMetric (A.param i) x).det * deriv (deriv area) 0)
      (A.integrationCell i) (volume : Measure (Vec l)) := by
  classical
  let _ := A.chartedSpace
  have hs (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hmin.2.1 θ.property
  choose N hN hNc using fun a : Fin d => A.exists_continuous_linkFrameJet_one hs u a
  choose B hB hBc using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hs a b
  let U (θ : Γ) := (u.val θ).val
  let C (θ : Γ) := ∑ a : Fin d, ‖N a θ‖^2
  let V (θ : Γ) := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b θ,U θ⟫_ℝ^2
  have hu : Continuous U := (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hC : Continuous C := continuous_finsetSum _ fun a _ => (hN a).norm.pow 2
  have hV : Continuous V := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ((hB a b).inner hu).pow 2
  apply (integrableOn_weighted_chartPullback A i (fun θ => C θ-V θ) (hC.sub hV)).congr
  filter_upwards [ae_restrict_mem (A.measurableSet_integrationCell i)] with x hx
  let q : (A.param i).source := ⟨x,hx.1⟩
  have h := (hasDerivAt_deriv_modelAngularNormalArea A hmin u i q).deriv
  rw [modelHigh_covariantGram_trace_eq_frame A u i q] at h
  have hcur (a b : Fin d) : B a b (A.param i x) = linkSecondFormFrame A i q a b := hBc a b i q
  apply congrArg (fun z => Real.sqrt (linkChartMetric (A.param i) x).det * z)
  simpa only [C,V,U,hNc _ i x hx.1,hcur,q] using h.symm

end Schauder.Analyticity
