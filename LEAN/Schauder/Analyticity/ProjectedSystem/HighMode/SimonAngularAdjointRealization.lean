import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointField
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint

/-! # The normal adjoint of a chart-represented angular flux -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {s : ℝ}

/-- The Euclidean divergence of a chart density has one entry per ambient component. -/
def angularFluxDivergenceVector (hs : finrank ℝ (Vec l) < 2*s) (h₀ : 0 ≤ s)
    (f : Fin d → Fin l → H^{s+1}(Vec l)) (x : Vec l) : Vec d :=
  WithLp.toLp 2 fun b => (chartBesselPointEvalL hs h₀ x
    (chartBesselDivergenceCLM (fun a : Fin l => EuclideanSpace.single a 1) (f b))).re

private theorem continuous_angularFluxDivergenceVector (hs : finrank ℝ (Vec l) < 2*s) (h₀ : 0 ≤ s)
    (f : Fin d → Fin l → H^{s+1}(Vec l)) : Continuous (angularFluxDivergenceVector hs h₀ f) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
  exact continuous_pi fun b => Complex.continuous_re.comp (chartBesselContinuousRep hs h₀
    (chartBesselDivergenceCLM (fun a : Fin l => EuclideanSpace.single a 1) (f b))).continuous

open private hasLineDerivAt_chartBesselContinuousRep besselDirection
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonFiniteCoverAngularDivergence

/-- On an open set of agreement the coordinate divergence is the sum of
ordinary directional derivatives of the physical flux itself. -/
theorem angularFluxDivergenceVector_apply_eq_lineDeriv
    (hs : finrank ℝ (Vec l) < 2*s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ (Vec l) < 2*(s+1)) (h₁ : 0 ≤ s+1)
    (f : Fin d → Fin l → H^{s+1}(Vec l)) (F : Fin d → Fin l → Vec l → ℝ)
    {O : Set (Vec l)} (hO : IsOpen O) {x : Vec l} (hx : x ∈ O)
    (hf : ∀ b a y, y ∈ O → (chartBesselPointEvalL hs' h₁ y (f b a)).re = F b a y) (b : Fin d) :
    angularFluxDivergenceVector hs h₀ f x b =
      ∑ a : Fin l, lineDeriv ℝ (F b a) x (EuclideanSpace.single a 1) := by
  let dir (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
  change (chartBesselPointEvalL hs h₀ x (chartBesselDivergenceCLM dir (f b))).re = _
  rw [chartBesselPointEvalL_divergence hs h₀ hs' h₁, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let v := dir a
  let G := chartBesselContinuousRep hs' h₁ (f b a)
  let z := chartBesselPointEvalL hs h₀ x (besselDirection v (f b a))
  have he : (fun y => (G y).re) =ᶠ[𝓝 x] F b a := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hf b a y hy
  have hG : HasLineDerivAt ℝ (G : Vec l → ℂ) z x v :=
    hasLineDerivAt_chartBesselContinuousRep hs h₀ hs' h₁ v (f b a) x
  have hR : HasLineDerivAt ℝ (fun y => (G y).re) z.re x v :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hG
  exact ((congrArg Complex.re hG.lineDeriv).trans hR.lineDeriv.symm).trans (he.lineDeriv_eq (𝕜 := ℝ))

/-- Above the Sobolev point-evaluation threshold the weak angular pairing
has a continuous normal adjoint. Its chart formula uses the negative divergence,
the reference volume density, and orthogonal projection onto the normal fiber. -/
theorem AnnularChartCover.exists_normalAngularAdjoint (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : finrank ℝ (Vec l) < 2*s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ (Vec l) < 2*(s+1)) (h₁ : 0 ≤ s+1)
    (W : SmoothNormalSection A → Γ → ℝ)
    (f : Fin D.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        AnnularChartCover.chartAngularTestPairing (D.index j)
          (fun b a y => (chartBesselPointEvalL hs' h₁ y (f j b a)).re) u x) :
    ∃ adj : C(Γ,Vec d),
      (∀ θ, adj θ = -∑ i, D.angularDivergencePiece i (D.angularAdjointPartition i)
        (angularFluxDivergenceVector hs h₀ (f i)) θ) ∧
      (∀ θ, adj θ ∈ sphericalNormalFiber Γ θ) ∧
      ∀ u : SmoothNormalSection A, (∫ θ, W u θ ∂A.riemannianVolume) =
        ∫ θ, ⟪adj θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let ρ := D.angularAdjointPartition
  let g (i : Fin D.count) := angularFluxDivergenceVector hs h₀ (f i)
  obtain ⟨V,hV,hN,hVint⟩ := D.exists_normalDivergenceField hsphere (fun i => ρ i)
    (fun i => (ρ i).property.continuous) D.angularAdjointPartition_subordinate g
    (fun i => (continuous_angularFluxDivergenceVector hs h₀ (f i)).continuousOn)
  refine ⟨-V,fun θ => congrArg Neg.neg (hV θ),fun θ => (sphericalNormalFiber Γ θ).neg_mem (hN θ),?_⟩
  intro u
  rw [D.integral_angularPairing_eq_neg_sum_divergence hs h₀ hs' h₁ W f hW u]
  simp only [ContinuousMap.neg_apply, inner_neg_left, integral_neg, neg_inj]
  rw [hVint u]
  apply Finset.sum_congr rfl
  intro i _
  let e := A.param (D.index i)
  let K := closedBall (D.center i) (D.radius i)
  have hc : K ⊆ e.source := closedBall_subset_simonAngularSource D i
  have hη : Continuous (fun θ => (u.val θ).val) := (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hu := hη.comp_continuousOn (e.continuousOn.mono hc)
  have hρ := (ρ i).property.continuous.comp_continuousOn (e.continuousOn.mono hc)
  have hi (b : Fin d) : IntegrableOn (fun x => ρ i (e x) * (u.val (e x)).val b * (g i x) b)
      (ball (D.center i) (D.radius i)) := by
    have hj := ((hρ.mul ((EuclideanSpace.proj b).continuous.comp_continuousOn hu)).mul
      (((EuclideanSpace.proj b).continuous.comp (continuous_angularFluxDivergenceVector hs h₀ (f i))).continuousOn
        (s := K))).integrableOn_compact (μ := volume) (isCompact_closedBall (D.center i) (D.radius i))
    exact hj.mono_set ball_subset_closedBall
  change (∑ b, ∫ x in ball (D.center i) (D.radius i), ρ i (e x) * (u.val (e x)).val b * (g i x) b) = _
  rw [← integral_finsetSum _ (fun b _ => hi b)]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (mul_comm _ _)

end
end Schauder.Analyticity
