import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-! # Data for the differentiated chart equation -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set TopologicalSpace
open scoped Gradient Topology

noncomputable section

variable {l d : ℕ}

/-- The scalar source when the nondivergence equation is differentiated in
direction `k` and its principal part is put in divergence form. The original
forcing contributes a separate flux in direction `k`. -/
def chartDerivativeSource (a : Fin l → Fin l → Vec l → ℝ) (u : Vec l → ℝ)
    (k : Fin l) (x : Vec l) : ℝ :=
  ∑ i : Fin l, ∑ j : Fin l,
    (chartPartial k (a i j) x * chartPartial i (chartPartial j u) x -
      chartPartial i (a i j) x * chartPartial j (chartPartial k u) x)

/-- The correction contains only first derivatives of the coefficients and
second derivatives of the height. It is continuous for a classical C² solution. -/
theorem continuousOn_chartDerivativeSource {U : Set (Vec l)} (hU : IsOpen U)
    {a : Fin l → Fin l → Vec l → ℝ} {u : Vec l → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U) (hu : ContDiffOn ℝ 2 u U) (k : Fin l) :
    ContinuousOn (chartDerivativeSource a u k) U := by
  have hD {g : Vec l → ℝ} (hg : ContDiffOn ℝ 1 g U) (i : Fin l) :
      ContinuousOn (chartPartial i g) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hDu (i : Fin l) : ContDiffOn ℝ 1 (chartPartial i u) U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by decide)).clm_apply contDiffOn_const
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hD (ha i j) k).mul (hD (hDu j) i)).sub ((hD (ha i j) i).mul (hD (hDu k) j))

/-- On a precompact subdomain the first chart derivative of a C² function
has an H¹ representative. The precise representative of its gradient agrees
at every interior point with the corresponding row of the classical Hessian. -/
theorem exists_chartPartial_H1_preciseGradient {U K : Set (Vec l)} (hU : IsOpen U)
    {u : Vec l → ℝ} (hu : ContDiffOn ℝ 2 u U) (Ω : Opens (Vec l))
    (hK : IsCompact K) (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U) (k : Fin l) :
    ∃ w : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict Ω] chartPartial k u ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict Ω] ∇ (chartPartial k u) ∧
      EqOn (TauCeti.MeasureTheory.preciseRepresentative volume
        (TauCeti.W1p.gradient w : Vec l → Vec l)) (∇ (chartPartial k u)) Ω := by
  have hDu : ContDiffOn ℝ 1 (chartPartial k u) U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by decide)).clm_apply contDiffOn_const
  obtain ⟨w, hw, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hU hDu hK hΩK hKU
  refine ⟨w, hw, hg, TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn
    Ω.isOpen (TauCeti.W1p.locallyIntegrableOn_gradient w) hg ?_⟩
  exact ((InnerProductSpace.toDual ℝ (Vec l)).symm.continuous.comp_continuousOn
    (hDu.continuousOn_fderiv_of_isOpen hU le_rfl)).mono (hΩK.trans hKU)

/-- Scalar projection of an ambient coordinate Hessian. Differentiability
on the open chart is sufficient for both applications of the chain rule. -/
theorem chartPartial_chartPartial_comp_linearFunctional {U : Set (Vec l)} (hU : IsOpen U)
    {u : Vec l → Vec d} (hu : ContDiffOn ℝ 2 u U) (L : Vec d →L[ℝ] ℝ)
    {p : Vec l} (hp : p ∈ U) (i j : Fin l) :
    chartPartial i (chartPartial j (fun x => L (u x))) p =
      L (chartPartial i (chartPartial j u) p) := by
  have hnear : chartPartial j (fun x => L (u x)) =ᶠ[𝓝 p] fun x => L (chartPartial j u x) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact congrArg (fun D : Vec l →L[ℝ] ℝ => D (EuclideanSpace.single j 1))
      (L.fderiv_comp_left ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)))
  have hDu : ContDiffOn ℝ 1 (chartPartial j u) U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by decide)).clm_apply contDiffOn_const
  change fderiv ℝ (chartPartial j (fun x => L (u x))) p (EuclideanSpace.single i 1) = _
  rw [hnear.fderiv_eq (𝕜 := ℝ)]
  exact congrArg (fun D : Vec l →L[ℝ] ℝ => D (EuclideanSpace.single i 1))
    (L.fderiv_comp_left ((hDu.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero))

end

end Schauder.Analyticity
