import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCanonicalHighHessian
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormDilation
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormPhysical
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

/-! # The initial mixed-norm and anchor estimate on the unit cylinder -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option cleanup.letToHave false in
/-- After dilation by `τ/16`, the mixed norm plus all three anchors are bounded
by a constant times the original smallness. The coefficient is independent of
the physical radius and the smallness parameter. -/
theorem SimonPhysicalSlice.exists_unitMixedNorm_le_with_hessian
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {K : ℝ} (hSimon : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ) (hs : 2 ≤ s)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    let ρ := τ/16
    let T := spineRescale (0 : Vec n) ρ
    let ZH := fun p => ρ⁻¹ • P.sobolevHeight s (T p)
    let Z0 := fun p => ρ⁻¹ • (P.gauge (T p)).1
    let Z1 := fun p => (P.gauge (T p)).2
    let Q := fun p => physicalCoordinateJetZero n _
      (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight (T p))
    let J := 18*(C+Cs s)+3*F
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M₁ : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n 1,
        has_cone_angular_blocks A hs ZH (fun x => x.1⁻¹ • ZH x) p (U p) (M₁ p) (H p)) ∧
      (∀ p ∈ cylinder n 1,
        lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q p) = p.1⁻¹ • ZH p ∧
        H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) ZH p)) ∧
      cylMinimalXOn A k α 1 (cylinder n 1) ZH Z0 Z1 U M₁ H +
        (cylSup 1 ZH + cylSup 1 Z0 + cylSup 1 (fun p => p.1 • Z1 p)) ≤
        ENNReal.ofReal (((physicalMixedNormConstant d n : ℝ)*J + (K+3*J))*ε) := by
  intro ρ T ZH Z0 Z1 Q J
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hρ₁ : ρ ≤ 1 := by dsimp only [ρ]; linarith only [hτ₁]
  have hfit : ‖(0 : Vec n)‖ + ρ ≤ ρ := by simp
  obtain ⟨hZ,hLower,U,M₁,H,hblocks,hExact,hX⟩ :=
    P.exists_cylMinimalXOn_le_with_hessian hτ hτ₁ hασ hσ₁ hε hC hCs s hs hF hχ hfrozen
  have hg : ContDiffOn ℝ 2 P.gauge (cylinder n ρ) := (P.gauge_contDiffOn_cylinder hτ).of_le (by simp)
  obtain ⟨hbr,hXr⟩ := cylMinimalXOn_spineRescale_le A hs k α 0 hρ hρ₁ hfit
    (P.sobolevHeight s) (Prod.fst ∘ P.gauge) (Prod.snd ∘ P.gauge) U M₁ H hZ hg.fst hg.snd hblocks
  have hfit' : ‖(0 : Vec n)‖ + ρ * 1 ≤ ρ := by simp
  have hUnit := exactHighAngularHessian_spineRescale A hsphere 0 hρ hfit'
    (hZ.of_le (by simp)) hLower hExact
  refine ⟨U ∘ T,M₁ ∘ T,H ∘ T,hbr,hUnit,?_⟩
  have ha := P.scaledAnchorBounds hSimon hτ hτ₁ (α.coe_nonneg.trans hασ) hσ₁ hε hC hCs s s
    (by omega) hF hχ hfrozen
  obtain hb := physicalAnchor_spineRescale_le (0 : Vec n) hρ hfit
    (P.sobolevHeight s) (Prod.fst ∘ P.gauge) (Prod.snd ∘ P.gauge)
  have hA : cylSup 1 ZH + cylSup 1 Z0 + cylSup 1 (fun p => p.1 • Z1 p) ≤
      ENNReal.ofReal ((K+3*J)*ε) := by
    refine hb.trans (le_trans (mul_le_mul_right ha (ENNReal.ofReal ρ⁻¹)) ?_)
    change ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (ρ*((K+3*J)*ε)) ≤ _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le), inv_mul_cancel_left₀ hρ.ne']
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg (by norm_num) (add_nonneg hC (hCs s)))
    (mul_nonneg (by norm_num) hF)
  have hKε := (norm_nonneg _).trans (hSimon.graph_bound 0 (mem_ball_self (by positivity)))
  have hAε : 0 ≤ (K+3*J)*ε := by
    rw [add_mul]
    exact add_nonneg hKε (mul_nonneg (mul_nonneg (by norm_num) hJ) hε)
  refine (add_le_add (hXr.trans hX) hA).trans_eq ?_
  change (physicalMixedNormConstant d n : ℝ≥0∞) * ENNReal.ofReal (J*ε) +
    ENNReal.ofReal ((K+3*J)*ε) = _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hJ hε)) hAε]
  congr 1
  ring

/-- The selected conical blocks and their mixed estimate. -/
theorem SimonPhysicalSlice.exists_unitMixedNorm_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {K : ℝ} (hSimon : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ) (hs : 2 ≤ s)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    let ρ := τ/16
    let T := spineRescale (0 : Vec n) ρ
    let ZH := fun p => ρ⁻¹ • P.sobolevHeight s (T p)
    let Z0 := fun p => ρ⁻¹ • (P.gauge (T p)).1
    let Z1 := fun p => (P.gauge (T p)).2
    let J := 18*(C+Cs s)+3*F
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M₁ : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n 1,
        has_cone_angular_blocks A hs ZH (fun x => x.1⁻¹ • ZH x) p (U p) (M₁ p) (H p)) ∧
      cylMinimalXOn A k α 1 (cylinder n 1) ZH Z0 Z1 U M₁ H +
        (cylSup 1 ZH + cylSup 1 Z0 + cylSup 1 (fun p => p.1 • Z1 p)) ≤
        ENNReal.ofReal (((physicalMixedNormConstant d n : ℝ)*J + (K+3*J))*ε) := by
  obtain ⟨U,M₁,H,hBlocks,_,hBound⟩ :=
    P.exists_unitMixedNorm_le_with_hessian hSimon hτ hτ₁ hασ hσ₁ hε hC hCs s hs hF hχ hfrozen
  exact ⟨U,M₁,H,hBlocks,hBound⟩


end Schauder.Analyticity
