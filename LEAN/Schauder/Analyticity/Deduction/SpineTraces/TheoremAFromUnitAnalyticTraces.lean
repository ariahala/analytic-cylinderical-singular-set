import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.TheoremAFromFrozenAnalyticTraces
import Schauder.Analyticity.Deduction.SpineTraces.TraceAnalyticDilation

/-! # The local Theorem A conclusion from the unit-cylinder spine traces -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

section Transport

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε r C₀ : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Analyticity of the actual unit spine extensions gives analyticity of the
four physical traces on the dilated ball. Only the center value carries a
factor of the inverse dilation in the unit traces. -/
theorem SimonPhysicalSlice.exists_analytic_frozenTraces_of_unitTraces
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q)
    (hτ : 0 < τ) (χ : ball (0 : Vec n) τ → SmoothNormalSection A) (s : ℕ)
    {R : ℝ} (hR₁ : R ≤ 1)
    (hΦ : AnalyticOnNhd ℝ (fun y => P.unitCenterExtension hτ (0,y)) (ball 0 R))
    (ha : AnalyticOnNhd ℝ (fun y => P.unitCenterRadialDerivativeExtension hτ (0,y)) (ball 0 R))
    (hβ : AnalyticOnNhd ℝ (fun y => P.unitLabelExtension hτ (0,y)) (ball 0 R))
    (hu : AnalyticOnNhd ℝ (fun y => P.unitDividedSobolevHeightExtension hτ χ s (0,y)) (ball 0 R)) :
    let S := ball (0 : Vec n) ((τ/16)*R)
    ∃ hSτ : (τ/16)*R ≤ τ,
      ∃ (a : Vec n → Vec d) (β : Vec n → ↥(linkDegreeOneSubspace A k))
        (u : Vec n → SmoothNormalSection A),
        (∀ y (hy : y ∈ S), let z : ball (0 : Vec n) τ := ⟨y, ball_subset_ball hSτ hy⟩
          a y = (q z).center ∧ β y = (q z).label ∧ u y = χ z) ∧
        AnalyticOnNhd ℝ Φ S ∧ AnalyticOnNhd ℝ a S ∧ AnalyticOnNhd ℝ β S ∧
        AnalyticOnNhd ℝ (fun y => smoothLinkSobolev A hsphere s (u y)) S := by
  classical
  let ρ := τ/16
  have hρ : 0 < ρ := by positivity
  have hSτ : ρ*R ≤ τ := by
    calc
      _ ≤ ρ*1 := mul_le_mul_of_nonneg_left hR₁ hρ.le
      _ ≤ τ := by dsimp only [ρ]; linarith only [hτ]
  let spine (y : Vec n) : ball (0 : Vec n) τ :=
    if hy : y ∈ ball 0 τ then ⟨y,hy⟩ else ⟨0,mem_ball_self hτ⟩
  have hspine (y : Vec n) (hy : y ∈ ball 0 τ) : spine y = ⟨y,hy⟩ := by
    simp only [spine, dite_eq_left hy]
  have hscaledSpine (y : ball (0 : Vec n) 1) : spine (ρ • y.val) = unitTraceSpine τ hτ y :=
    hspine _ (unitTraceSpine τ hτ y).property
  let a := fun y => (q (spine y)).center
  let β := fun y => (q (spine y)).label
  let u := fun y => χ (spine y)
  refine ⟨hSτ,a,β,u,?_,?_,?_,?_,?_⟩
  · intro y hy
    simp only [a,β,u,hspine y (ball_subset_ball hSτ hy),and_self]
  · apply analyticOnNhd_ball_of_dilated_center_trace hρ
    refine hΦ.congr isOpen_ball fun y hy => ?_
    let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hy⟩
    change P.unitCenterExtension hτ (0,z.val) = ρ⁻¹ • Φ (ρ • z.val)
    rw [SimonPhysicalSlice.unitCenterExtension,unitSpineExtension_at_spine]
    rfl
  · apply analyticOnNhd_ball_of_dilated_trace hρ
    refine ha.congr isOpen_ball fun y hy => ?_
    let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hy⟩
    change P.unitCenterRadialDerivativeExtension hτ (0,z.val) = a (ρ • z.val)
    rw [SimonPhysicalSlice.unitCenterRadialDerivativeExtension,unitSpineExtension_at_spine]
    exact congrArg (fun w => (q w).center) (hscaledSpine z).symm
  · apply analyticOnNhd_ball_of_dilated_trace hρ
    refine hβ.congr isOpen_ball fun y hy => ?_
    let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hy⟩
    change P.unitLabelExtension hτ (0,z.val) = β (ρ • z.val)
    rw [SimonPhysicalSlice.unitLabelExtension,unitSpineExtension_at_spine]
    exact congrArg (fun w => (q w).label) (hscaledSpine z).symm
  · apply analyticOnNhd_ball_of_dilated_trace hρ
    refine hu.congr isOpen_ball fun y hy => ?_
    let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hy⟩
    change P.unitDividedSobolevHeightExtension hτ χ s (0,z.val) =
      smoothLinkSobolev A hsphere s (u (ρ • z.val))
    rw [SimonPhysicalSlice.unitDividedSobolevHeightExtension,unitSpineExtension_at_spine]
    exact congrArg (fun w => smoothLinkSobolev A hsphere s (χ w)) (hscaledSpine z).symm

end Transport

/-- For the actual unit-dilated Simon fields, analyticity of the four axial
restrictions gives the local Theorem A conclusion at the physical radius.
The excess threshold is fixed before the choice of surface or slice. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_unit_analyticTraces
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1) (hs : l + 3 ≤ s)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K)
    {U O : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (hU₀ : 0 ∈ U) (hv : v 0 = 0)
    (hO : IsOpen O) (hO₀ : 0 ∈ O) (hdom : O ⊆ chart.domain)
    (hmatch : ∀ β : chart.domain, β.val ∈ O → (chart.height β).val = v β.val)
    (H : ℝ) (hH : 0 ≤ H) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τ ε r η C₀ : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
        {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
        SimonData chart M Φ b σ τ K ε bounds → 0 < σ → ∀ hτ : 0 < τ, 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
        (∀ y, IsFrozenSimonProfile chart hsphere Φ b v r η y.val (q y) (χ y)) →
        FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε) →
        ∀ (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q) {R : ℝ},
          0 < R → R ≤ 1 →
          AnalyticOnNhd ℝ (fun y => P.unitCenterExtension hτ (0,y)) (ball 0 R) →
          AnalyticOnNhd ℝ (fun y => P.unitCenterRadialDerivativeExtension hτ (0,y)) (ball 0 R) →
          AnalyticOnNhd ℝ (fun y => P.unitLabelExtension hτ (0,y)) (ball 0 R) →
          AnalyticOnNhd ℝ (fun y => P.unitDividedSobolevHeightExtension hτ χ s (0,y)) (ball 0 R) →
          AnalyticCylindricalStratum chart M Φ b (min ((τ/16)*R) (τ/64)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨ε₀,hε₀,hlocal⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_frozen_analyticTraces C hsphere hs hk hl
      hcone hint K hK hgeom hU hU₀ hv hO hO₀ hdom hmatch H hH
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε r η C₀ M Φ b bounds Cs q χ hSimon hσ hτ hτ₂ hε hsmall hprofile hfrozen P R hR hR₁ hΦ ha hβ hu
  obtain ⟨hRτ,a,β,u,hrep,hΦ',ha',hβ',hu'⟩ := P.exists_analytic_frozenTraces_of_unitTraces hτ χ s hR₁ hΦ ha hβ hu
  have hR' : 0 < (τ/16)*R := by positivity
  exact hlocal hSimon hσ hτ hτ₂ hε hsmall hprofile hfrozen hR' hRτ hΦ' a β u hrep ha' hβ' hu'

end Schauder.Analyticity
