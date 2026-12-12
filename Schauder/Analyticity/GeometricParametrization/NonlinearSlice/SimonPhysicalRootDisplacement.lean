import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonAngularC2Comparison

/-! # Quantitative proximity of the actual physical intersection roots -/

namespace Schauder.Analyticity

open Metric Set
open scoped ENNReal

variable {d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

/-- In the inner annulus, the horizontal radius and angle of a physical root
are controlled by the geometric errors in the residual equation. In
particular, the estimate applies to a root from an existing solve and does
not use the radius in which that solve found it. -/
theorem UnitAnnulusPhysicalIsRoot.dist_model_le_of_residual_bounds
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {u : UnitAnnulusPhysicalBase Γ n → Vec d} {a : Vec d} {b : B}
    {r s : ℝ} {θ ω : Γ} {y : Vec n} {w : Vec d}
    (hr : 2/3 ≤ r) (hs : 0 ≤ s)
    (hRoot : UnitAnnulusPhysicalIsRoot Θ T u a b (r,θ,y) (s,ω,w)) {error : ℝ}
    (hError : ‖a‖ + r * ‖Θ (b,θ) - θ.val‖ + ‖T (b,θ) w‖ + ‖u (s,ω,y)‖ ≤ error) :
    dist (s,ω,w) (unitAnnulusPhysicalModel (r,θ,y)) ≤ max (3*error) ‖w‖ := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 2/3).trans hr
  have hEq : s • ω.val + u (s,ω,y) = a + r • Θ (b,θ) + T (b,θ) w := sub_eq_zero.mp hRoot.2
  have hSub : s • ω.val - r • θ.val =
      a + r • (Θ (b,θ) - θ.val) + T (b,θ) w - u (s,ω,y) := by
    rw [eq_sub_of_add_eq hEq, smul_sub]
    abel
  have hCone : dist (s • ω.val) (r • θ.val) ≤ error := by
    rw [dist_eq_norm, hSub]
    calc
      _ ≤ ‖a + r • (Θ (b,θ) - θ.val) + T (b,θ) w‖ + ‖u (s,ω,y)‖ := norm_sub_le _ _
      _ ≤ ‖a + r • (Θ (b,θ) - θ.val)‖ + ‖T (b,θ) w‖ + ‖u (s,ω,y)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖a‖ + ‖r • (Θ (b,θ) - θ.val)‖ + ‖T (b,θ) w‖ + ‖u (s,ω,y)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ error := by rwa [norm_smul, Real.norm_of_nonneg hr₀]
  have hPolar := conePoint_polar_dist_le hsphere hs hr₀ ω θ
  have hE : 0 ≤ error := dist_nonneg.trans hCone
  have hRad : dist s r ≤ 3*error := (hPolar.1.trans hCone).trans (by linarith only [hE])
  have hAngular : dist ω θ ≤ 3*error := by
    have h₁ := hPolar.2.trans (mul_le_mul_of_nonneg_left hCone (by norm_num))
    have h₂ := mul_le_mul_of_nonneg_right hr (dist_nonneg (x := ω) (y := θ))
    linarith only [h₁,h₂]
  change max (dist s r) (max (dist ω θ) (dist w 0)) ≤ max (3*error) ‖w‖
  rw [dist_zero_right]
  exact max_le (hRad.trans (le_max_left _ _)) (max_le_max hAngular le_rfl)

variable {l k : ℕ} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E : ℝ}
variable {σ τ ε C : ℝ} {bounds : ℕ → ℝ → ℝ} {Cs : ℕ → ℝ}
variable {χ : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The angular estimate for the divided physical height gives the
corresponding bound for the actual normal component in the unit chart. -/
theorem SimonPhysicalSlice.norm_solvedNormal_le_of_angularC2_smallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+1)) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {ψ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ χ ψ σ (H*ε))
    (hχ : ∀ y θ, ((ψ y).val θ).val = (χ y).normal θ)
    (c : SimonAnnularCenter n τ) (hρ₁ : c.val.1 ≤ 1)
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E)
    (hHeight : EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val))
    {e : Point n} (he : e ∈ ball ((1,0) : Point n) (1/8))
    (θ : Γ) : ‖u.normal e θ‖ ≤ e.1*((D.angularC2SobolevConstant hsphere * (Cs (l+1)+H))*ε) := by
  let p := spineRescale c.val.2 c.val.1 e
  let J := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
  have hc : 0 < c.val.1 := c.property.1.1
  have hpBall : p ∈ physicalAnnularBaseBall c.val := by
    rw [← image_spineRescale_unitBaseBall hc]
    exact ⟨e,he,rfl⟩
  have hePos : 0 < e.1 := by
    have h := (le_max_left (dist e.1 (1 : ℝ)) (dist e.2 0)).trans_lt (mem_ball.mp he)
    rw [Real.dist_eq, abs_lt] at h
    linarith only [h.1]
  have hJ : 0 ≤ J*ε :=
    mul_nonneg (mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg hCs hH)) hε
  have hC2 : D.angularC2Norm (P.dividedHeight p) ≤ ENNReal.ofReal (J*ε) :=
    P.angularC2_smallness D hCs hε hσ hf hχ c hρ₁ hpBall
  have hDiv : ‖P.dividedHeight p θ‖ ≤ J*ε :=
    (ENNReal.ofReal_le_ofReal_iff hJ).mp ((D.norm_apply_le_angularC2Norm _ θ).trans hC2)
  have hNorm : e.1 • P.dividedHeight p θ = u.normal e θ := by
    unfold SimonPhysicalSlice.dividedHeight
    rw [ContinuousMap.smul_apply, hHeight hpBall]
    change e.1 • p.1⁻¹ • physicalAnnularHeight c.val u.normal
      (spineRescale c.val.2 c.val.1 e) θ = _
    rw [physicalAnnularHeight_spineRescale c.property.1.1.ne', ContinuousMap.smul_apply,
      smul_smul, smul_smul]
    change (e.1 * (c.val.1 * e.1)⁻¹ * c.val.1) • u.normal e θ = _
    have hCoef : e.1 * (c.val.1 * e.1)⁻¹ * c.val.1 = 1 := by
      field_simp [hc.ne', hePos.ne']
    rw [hCoef, one_smul]
  rw [← hNorm, norm_smul, Real.norm_of_nonneg hePos.le]
  exact mul_le_mul_of_nonneg_left hDiv hePos.le

/-- Shrink the actual root representatives to the radius required by a local
inverse. The error budget uses the chosen gauge and normal field, and a
supremum bound for the same horizontal witness on its controlled domain. -/
theorem SolvedSimonAnnulus.hasPhysicalAngularRoots_of_core_residual_small
    {c : Point n} (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (hη : η ≤ 1/64) {e : Point n} (he : e ∈ ball ((1,0) : Point n) (1/8))
    {U μ : ℝ} (hU : ∀ p ∈ witnessParameterRegion Γ n 2, ‖u.horizontal p‖ ≤ U)
    (hSmall : ∀ θ : Γ,
      max (3*(‖(u.gauge e).1‖ + e.1 * ‖linkDirection (v (u.gauge e).2) θ - θ.val‖ +
        ‖linkPolarNormalTransportAt (v (u.gauge e).2) θ (u.normal e θ)‖ + U))
        ‖u.normal e θ‖ < μ) :
    HasPhysicalAngularRoots (fun a => linkDirection (v a.1) a.2)
      (fun a => linkPolarNormalTransportAt (v a.1) a.2)
      u.horizontal μ e (u.gauge e) (u.normal e) := by
  intro θ
  obtain ⟨s,ω,hRootBall,hRoot⟩ := (u.solved e (closedBall_subset_unitAnnulusNormalizedBase n
    (ball_subset_closedBall he))).roots θ
  have hBase : |e.1-1| < 1/8 ∧ ‖e.2‖ < 1/8 := by
    simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,dist_zero_right,max_lt_iff] using he
  have hRad : |s-e.1| < η := (le_max_left (dist s e.1) _).trans_lt hRootBall
  have hePos : 2/3 ≤ e.1 := by linarith only [(abs_lt.mp hBase.1).1]
  have hWitness : (s,ω,e.2) ∈ witnessParameterRegion Γ n 2 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · linarith only [(abs_lt.mp hRad).1,(abs_lt.mp hBase.1).1,hη]
    · linarith only [(abs_lt.mp hRad).2,(abs_lt.mp hBase.1).2,hη]
    · linarith only [hBase.2]
  have hs : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1/3).trans hWitness.1.1.le
  have hClose := hRoot.dist_model_le_of_residual_bounds hsphere hePos hs
    (add_le_add le_rfl (hU _ hWitness))
  exact ⟨s,ω,mem_ball.mpr (hClose.trans_lt (hSmall θ)),hRoot⟩

end Schauder.Analyticity
