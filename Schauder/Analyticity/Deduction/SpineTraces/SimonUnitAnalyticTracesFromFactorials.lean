import Schauder.Analyticity.Deduction.SpineTraces.HighModeAnalyticTrace
import Schauder.Analyticity.Deduction.SpineTraces.LowModeAnalyticTraces
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonUnitHighCanonicalRepresentation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonUnitHighSobolevSmoothness
import Schauder.Analyticity.Deduction.SpineTraces.SimonUnitRadialTraceInputs

/-! # The four analytic spine traces from one unit mixed factorial estimate -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε r C₀ : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option maxHeartbeats 900000 in
/-- One factorial estimate on the actual unit fields gives the four analytic
traces when its high angular Hessian and lower-order value are the exact
ones of the canonical divided height. -/
theorem SimonPhysicalSlice.unitAnalyticTraces_of_factorial_cylMinimalXOn
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q)
    (hτ : 0 < τ) (hs : 2 ≤ s) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (htr : P.HasSpineTraces χ) {R C L : ℝ} {α : ℝ≥0}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hX : ∀ (m : ℕ) (j : Fin m → Fin n),
      let Z := cylinderTangentialCoordinateDeriv m j
        (fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p))
      let Q := cylinderTangentialCoordinateDeriv m j (P.unitDividedSobolevHeight (s + 2))
      ∃ (U : Point n → LinkTensorSobolev A 1 s)
        (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s),
        cylMinimalXOn A k α 1 (cylinder n R) Z
          (cylinderTangentialCoordinateDeriv m j P.unitCenter)
          (cylinderTangentialCoordinateDeriv m j P.unitLabel) U W H ≤
            ENNReal.ofReal (C * L ^ m * (m.factorial : ℝ)) ∧
        (∀ p ∈ cylinder n R,
          lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • Z p) ∧
        (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Z p))) :
    AnalyticOnNhd ℝ (fun y => P.unitCenterExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitCenterRadialDerivativeExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitLabelExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitDividedSobolevHeightExtension hτ χ (s + 2) (0,y)) (ball 0 R) := by
  let Z : Point n → LinkSobolev A s :=
    fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p)
  have hR' : R ≤ (17/16 : ℝ) := hR₁.trans (by norm_num)
  have hsub : cylinder n R ⊆ cylinder n (17/16) :=
    prod_mono (Ioo_subset_Ioo_right hR') (ball_subset_ball hR')
  obtain ⟨_,hCenter,hLabel⟩ := P.unitFields_contDiffOn hτ
  have hCenter' : ContDiffOn ℝ ∞ P.unitCenter (cylinder n R) := hCenter.mono hsub
  have hLabel' : ContDiffOn ℝ ∞ P.unitLabel (cylinder n R) := hLabel.mono hsub
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hLimits := P.unitSpineTraceLimits_on_subcylinder hτ htr hR₁
  have hRadial (y : Vec n) (hy : y ∈ ball 0 R) :
      Tendsto (fun t => dirDeriv (radialDir n) P.unitCenter (t,y)) (𝓝[Ioo 0 R] 0)
        (𝓝 (P.unitCenterRadialDerivativeExtension hτ (0,y))) := by
    refine (hLimits y hy).2.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hline : HasDerivAt (fun z : ℝ => (z,y)) ((1,0) : Point n) t := by
      simpa only [id_eq] using ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have hmem : (t,y) ∈ cylinder n R := ⟨ht,hy⟩
    have hc : ContDiffAt ℝ ∞ P.unitCenter (t,y) := hCenter'.contDiffAt (hOpen.mem_nhds hmem)
    have hd : DifferentiableAt ℝ P.unitCenter (t,y) := hc.differentiableAt (by simp)
    change deriv (fun z : ℝ => P.unitCenter (z,y)) t = fderiv ℝ P.unitCenter (t,y) (1,0)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
  obtain ⟨hΦ,ha,hβ⟩ := analytic_lowModeTraces_of_factorial_cylMinimalXOn (zH := Z)
    A k hR hα hα₁ hC hL hCenter' hLabel' (fun y hy => (hLimits y hy).1)
    hRadial (fun y hy => (hLimits y hy).2.2.1) (fun m j => by
      obtain ⟨U,W,H,hMix,_,_⟩ := hX m j
      exact ⟨U,W,H,hMix⟩)
  refine ⟨hΦ,ha,hβ,?_⟩
  exact analytic_highModeTrace_of_factorial_cylMinimalXOn A hsphere hs k hR hα
    hC (zero_lt_one.trans_le hL) (P.unitDividedSobolevHeight_contDiffOn_of_physicalSlice hτ (s+2) hR₁)
    (fun y hy => (hLimits y hy).2.2.2 (s+2) (by omega)) hX

/-- The unit derivative bounds using the angular Hessian of the actual
slice. The first and mixed angular tensors can be supplied for each word. -/
def SimonPhysicalSlice.HasUnitFactorialMixedBound
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q)
    (s : ℕ) (α : ℝ≥0) (R C L : ℝ) : Prop :=
  let ρ := τ / 16
  let T := spineRescale (0 : Vec n) ρ
  let z := P.sobolevHeight s
  let W := fun p : Point n => p.1⁻¹ • z p
  let Q := fun p =>
    physicalCoordinateJetZero n _ (physicalAngularSobolevJet A hsphere (s + 2) 0 P.dividedHeight p)
  let G := fun p =>
    physicalCoordinateJetOne n _ (physicalAngularSobolevJet A hsphere (s + 1) 1 P.dividedHeight p)
  let Z := fun p => ρ⁻¹ • z (T p)
  let H := canonicalHighAngularHessian A hsphere W Q G ∘ T
  ∀ (m : ℕ) (j : Fin m → Fin n),
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (V : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)),
      cylMinimalXOn A k α 1 (cylinder n R) (cylinderTangentialCoordinateDeriv m j Z)
        (cylinderTangentialCoordinateDeriv m j P.unitCenter)
        (cylinderTangentialCoordinateDeriv m j P.unitLabel) U V
        (cylinderTangentialCoordinateDeriv m j H) ≤ ENNReal.ofReal (C * L ^ m * (m.factorial : ℝ))

/-- The factorial bound on the actual unit fields suffices for all four
analytic traces. The differentiated tensor identities follow from the
canonical geometry of the same slice. -/
theorem SimonPhysicalSlice.unitAnalyticTraces_of_factorial_canonicalHessian
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q)
    (hτ : 0 < τ) (hs : 2 ≤ s) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (htr : P.HasSpineTraces χ) (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    {R C L : ℝ} {α : ℝ≥0} (hR : 0 < R) (hR₁ : R ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hX : P.HasUnitFactorialMixedBound s α R C L) :
    AnalyticOnNhd ℝ (fun y => P.unitCenterExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitCenterRadialDerivativeExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitLabelExtension hτ (0,y)) (ball 0 R) ∧
      AnalyticOnNhd ℝ (fun y => P.unitDividedSobolevHeightExtension hτ χ (s + 2) (0,y)) (ball 0 R) := by
  apply P.unitAnalyticTraces_of_factorial_cylMinimalXOn hτ hs htr hR hR₁ hα hα₁ hC hL
  intro m j
  obtain ⟨U,V,hMixed⟩ := hX m j
  have hsubset : cylinder n R ⊆ cylinder n 1 :=
    prod_mono (Ioo_subset_Ioo_right hR₁) (ball_subset_ball hR₁)
  have hExact := P.canonicalHighAngularHessian_unitDivided_tangential_eq hτ s hχ m j
  exact ⟨U,V,_,hMixed,fun p hp => (hExact p (hsubset hp)).1,fun p hp => (hExact p (hsubset hp)).2⟩

end Schauder.Analyticity
