import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalGaugeSmallness
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonAngularC2Comparison

/-! # Radial control of the reconstructed slice -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

open private norm_le_of_physicalAnnularHolderNorm_le_at from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*}

/-- The reconstructed point is at transverse distance r from its spine
point up to the center error and transported height. The axial coordinates
agree, so this is also the distance in split coordinates. -/
theorem abs_dist_simonSlicePoint_spine_sub_radius_le
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : B → NormalSection Γ)
    (V : Point n → C(Γ, Vec d)) (G : Point n → Vec d × B) (Φ : Vec n → Vec d)
    {p : Point n} (hp : 0 ≤ p.1) (θ : Γ) {δA δh : ℝ}
    (hA : ‖(G p).1 - Φ p.2‖ ≤ δA*p.1)
    (hV : ‖V p θ‖ ≤ δh*p.1)
    (hT : ‖linkPolarNormalTransportAt (v (G p).2) θ‖ ≤ 1) :
    |dist (simonSlicePoint v V G p θ) (Φ p.2,p.2) - p.1| ≤ (δA+δh)*p.1 := by
  let X := (simonSlicePoint v V G p θ).1
  let L := p.1 • linkDirection (v (G p).2) θ
  let F := linkPolarNormalTransportAt (v (G p).2) θ
  have hL : ‖L‖ = p.1 := by
    have hθ := linkDirection_mem_sphere (v (G p).2) θ (hsphere θ)
    rw [mem_sphere, dist_zero_right] at hθ
    simp only [L, norm_smul, Real.norm_of_nonneg hp, hθ, mul_one]
  have hdist : dist (simonSlicePoint v V G p θ) (Φ p.2,p.2) = ‖X - Φ p.2‖ := by
    rw [Prod.dist_eq]
    change max (dist X (Φ p.2)) (dist p.2 p.2) = _
    rw [dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  have he : X - Φ p.2 - L = (G p).1 - Φ p.2 + F (V p θ) := by
    change (G p).1 + L + F (V p θ) - Φ p.2 - L = _
    abel
  have hF : ‖F (V p θ)‖ ≤ δh*p.1 := by
    apply ((F.le_opNorm _).trans ?_).trans hV
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg (V p θ))
  rw [hdist]
  calc
    _ = |‖X - Φ p.2‖ - ‖L‖| := by rw [hL]
    _ ≤ ‖X - Φ p.2 - L‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := by
      rw [he, add_mul]
      exact (norm_add_le _ _).trans (add_le_add hA hF)

/-- A collision has a common spine coordinate. With relative distance error
at most 1/32, either parameter's physical annular ball contains both base
points. -/
theorem simonSlicePoint_collision_mem_physicalAnnularBaseBall
    {v : B → NormalSection Γ} {V : Point n → C(Γ, Vec d)}
    {G : Point n → Vec d × B} {Φ : Vec n → Vec d}
    {p q : Point n} {θ φ : Γ} {δ : ℝ}
    (hp : 0 < p.1) (hq : 0 < q.1) (hδ : δ ≤ 1/32)
    (hP : |dist (simonSlicePoint v V G p θ) (Φ p.2,p.2) - p.1| ≤ δ*p.1)
    (hQ : |dist (simonSlicePoint v V G q φ) (Φ q.2,q.2) - q.1| ≤ δ*q.1)
    (hEq : simonSlicePoint v V G p θ = simonSlicePoint v V G q φ) :
    p.2 = q.2 ∧ |p.1-q.1| ≤ δ*(p.1+q.1) ∧
      q ∈ physicalAnnularBaseBall p ∧ p ∈ physicalAnnularBaseBall q := by
  have hy' := congrArg (Prod.snd : Vec d × Vec n → Vec n) hEq
  have hy : p.2 = q.2 := hy'
  let a := dist (simonSlicePoint v V G p θ) (Φ p.2,p.2)
  have he : dist (simonSlicePoint v V G q φ) (Φ q.2,q.2) = a := by
    rw [← hEq, ← hy]
  rw [he] at hQ
  have hg : |p.1-q.1| ≤ δ*(p.1+q.1) := by
    calc
      |p.1-q.1| = |(p.1-a)+(a-q.1)| := by
        rw [show (p.1-a)+(a-q.1) = p.1-q.1 by ring]
      _ ≤ |p.1-a|+|a-q.1| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_sub_comm p.1 a, mul_add]
        exact add_le_add hP hQ
  have hb := hg.trans (mul_le_mul_of_nonneg_right hδ (add_nonneg hp.le hq.le))
  have hplus := (le_abs_self (p.1-q.1)).trans hb
  have hminus := (neg_le_abs (p.1-q.1)).trans hb
  have hpr : |p.1-q.1| < p.1/8 := by linarith only [hb, hminus, hp]
  have hqr : |p.1-q.1| < q.1/8 := by linarith only [hb, hplus, hq]
  refine ⟨hy, hg, ?_, ?_⟩
  · change dist q p < p.1/8
    rw [Prod.dist_eq, Real.dist_eq, hy, dist_self, max_eq_left (abs_nonneg (q.1-p.1)),
      abs_sub_comm q.1 p.1]
    exact hpr
  · change dist p q < q.1/8
    rw [Prod.dist_eq, Real.dist_eq, hy, dist_self, max_eq_left (abs_nonneg (p.1-q.1))]
    exact hqr

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- On the full annular base the distance error of the reconstructed slice
uses the actual normalized center and height. -/
theorem SimonPhysicalSlice.abs_dist_slicePoint_spine_sub_radius_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε))
    (c : SimonAnnularCenter n τ) (θ : Γ) {Ch : ℝ}
    (hV : ‖P.height c.val θ‖ ≤ (Ch*ε)*c.val.1)
    (hT : ‖linkPolarNormalTransportAt (v (P.gauge c.val).2) θ‖ ≤ 1) :
    |dist (simonSlicePoint v P.height P.gauge c.val θ) (Φ c.val.2,c.val.2) - c.val.1| ≤
      ((H+2*C+Ch)*ε)*c.val.1 := by
  have hr : 0 < c.val.1 := c.property.1.1
  have hs := P.gaugeSmallness hτ₁ hσ hε hC hfrozen c.spine c.property.1
  have hA : ‖(P.gauge c.val).1 - Φ c.val.2‖ ≤ ((H+2*C)*ε)*c.val.1 := by
    apply (div_le_iff₀ hr).mp
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hs
  have h := abs_dist_simonSlicePoint_spine_sub_radius_le hsphere v P.height P.gauge Φ
    hr.le θ hA hV hT
  convert h using 1
  ring

/-- Reconstruction of the same point puts the two actual parameters in a
common physical annulus under the uniform smallness bound. -/
theorem SimonPhysicalSlice.slicePoint_collision_comparableRadii
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε))
    {c c' : SimonAnnularCenter n τ} {θ φ : Γ} {Ch : ℝ}
    (hsmall : (H+2*C+Ch)*ε ≤ 1/32)
    (hV : ‖P.height c.val θ‖ ≤ (Ch*ε)*c.val.1)
    (hV' : ‖P.height c'.val φ‖ ≤ (Ch*ε)*c'.val.1)
    (hT : ‖linkPolarNormalTransportAt (v (P.gauge c.val).2) θ‖ ≤ 1)
    (hT' : ‖linkPolarNormalTransportAt (v (P.gauge c'.val).2) φ‖ ≤ 1)
    (heq : simonSlicePoint v P.height P.gauge c.val θ =
      simonSlicePoint v P.height P.gauge c'.val φ) :
    c.val.2 = c'.val.2 ∧ |c.val.1-c'.val.1| ≤ ((H+2*C+Ch)*ε)*(c.val.1+c'.val.1) ∧
      c'.val ∈ physicalAnnularBaseBall c.val ∧ c.val ∈ physicalAnnularBaseBall c'.val :=
  simonSlicePoint_collision_mem_physicalAnnularBaseBall c.property.1.1 c'.property.1.1 hsmall
    (P.abs_dist_slicePoint_spine_sub_radius_le hτ₁ hσ hε hC hfrozen c θ hV hT)
    (P.abs_dist_slicePoint_spine_sub_radius_le hτ₁ hσ hε hC hfrozen c' φ hV' hT') heq

/-- The angular C² estimate on the actual physical height supplies the
pointwise input for common-ball localization of collisions. -/
theorem SimonPhysicalSlice.slicePoint_collision_comparableRadii_of_angularC2
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε)
    (hC : 0 ≤ C) (hCs : 0 ≤ Cs (l+1))
    {H : ℝ} (hH : 0 ≤ H) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    {c c' : SimonAnnularCenter n τ} {θ φ : Γ}
    (hsmall : (H+2*C+D.angularC2SobolevConstant hsphere*(Cs (l+1)+H))*ε ≤ 1/32)
    (hT : ‖linkPolarNormalTransportAt (v (P.gauge c.val).2) θ‖ ≤ 1)
    (hT' : ‖linkPolarNormalTransportAt (v (P.gauge c'.val).2) φ‖ ≤ 1)
    (heq : simonSlicePoint v P.height P.gauge c.val θ =
      simonSlicePoint v P.height P.gauge c'.val φ) :
    c.val.2 = c'.val.2 ∧
      |c.val.1-c'.val.1| ≤ ((H+2*C+D.angularC2SobolevConstant hsphere*(Cs (l+1)+H))*ε)*(c.val.1+c'.val.1) ∧
      c'.val ∈ physicalAnnularBaseBall c.val ∧ c.val ∈ physicalAnnularBaseBall c'.val :=
  P.slicePoint_collision_comparableRadii hτ₁ hσ hε hC hf hsmall
    (P.norm_height_le_of_angularC2_smallness D hCs hε hσ hH hf hχ c
      (by linarith only [c.property.1.2,hτ₁]) θ)
    (P.norm_height_le_of_angularC2_smallness D hCs hε hσ hH hf hχ c'
      (by linarith only [c'.property.1.2,hτ₁]) φ)
    hT hT' heq

/-- The first center derivative and radius-weighted first label derivative are
small on the full physical base. The frozen affine differential accounts for
the center value and tilt, and the frozen label has zero first derivative. -/
theorem SimonPhysicalSlice.gaugeSlopeSmallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε))
    (c : SimonAnnularCenter n τ) :
    ‖fderiv ℝ (Prod.fst ∘ P.gauge) c.val‖ +
      c.val.1*‖fderiv ℝ (Prod.snd ∘ P.gauge) c.val‖ ≤ (H+2*C)*ε := by
  have hr : 0 < c.val.1 := c.property.1.1
  have hrPow : c.val.1^σ ≤ 1 :=
    Real.rpow_le_one hr.le (by linarith only [c.property.1.2,hτ₁]) hσ
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hr (by norm_num))
  have hm : 0 ≤ (C*ε)*c.val.1^σ := mul_nonneg (mul_nonneg hC hε) (Real.rpow_nonneg hr.le _)
  have hm' : (C*ε)*c.val.1^σ ≤ C*ε := mul_le_of_le_one_right (mul_nonneg hC hε) hrPow
  have hsm := P.gauge_smooth.mono (subset_iUnion (fun j : SimonAnnularCenter n τ =>
    physicalAnnularBaseBall j.val) c)
  have h := (P.gauge_estimate c 0 le_rfl (by norm_num)).sub_frozen hsm
  let L := fderiv ℝ Φ c.val.2
  let a := (q c.spine).center
  let jA := iteratedFDeriv ℝ 1 (Prod.fst ∘ P.gauge) c.val
  have hA : ‖jA - frozenCenterJet L a 0‖ ≤ C*ε := by
    have h' := (norm_le_of_physicalAnnularHolderNorm_le_at hm (h.1 0 (Nat.zero_le 1)) hp).trans hm'
    simp only [pow_zero, one_smul] at h'
    exact h'
  have hfA : ‖frozenCenterJet L a 0‖ ≤ ‖L‖ + ‖a‖ := by
    simpa only [frozenCenterJet, LinearIsometryEquiv.norm_map] using norm_frozenCenterDerivative_le L a
  have hAn : ‖jA‖ ≤ C*ε + (‖L‖ + ‖a‖) := by
    have h' := (norm_add_le (jA - frozenCenterJet L a 0) (frozenCenterJet L a 0)).trans
      (add_le_add hA hfA)
    simpa only [sub_add_cancel] using h'
  have hBn : c.val.1*‖fderiv ℝ (Prod.snd ∘ P.gauge) c.val‖ ≤ C*ε := by
    have h' := (norm_le_of_physicalAnnularHolderNorm_le_at hm (h.2 1 (by norm_num)) hp).trans hm'
    simp only [frozenLabelJet, sub_zero, pow_one] at h'
    let F := Prod.snd ∘ P.gauge
    let T := c.val.1 • iteratedFDeriv ℝ 1 F c.val
    have hT : ‖T‖ ≤ C*ε := h'
    have hF : ‖fderiv ℝ F c.val‖ ≤ (C*ε)/c.val.1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg hC hε) hr.le)
      intro x
      have hTX := (T.le_opNorm (fun _ => x)).trans
        (mul_le_mul_of_nonneg_right hT (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      have hx : c.val.1 * ‖fderiv ℝ F c.val x‖ ≤ (C*ε)*‖x‖ := by
        simpa only [T, smul_apply, iteratedFDeriv_one_apply,
          Fin.prod_univ_one, norm_smul, Real.norm_of_nonneg hr.le] using hTX
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hx)
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hr).mp hF)
  have hAlow : ‖fderiv ℝ (Prod.fst ∘ P.gauge) c.val‖ ≤ C*ε + (‖L‖ + ‖a‖) := by
    simpa only [jA, norm_iteratedFDeriv_one] using hAn
  have hf := hfrozen.1 c.spine
  change ‖smoothLinkSobolev A hsphere (s+2) (χ c.spine)‖ + ‖a‖ + ‖L‖ +
    ‖(q c.spine).label‖ ≤ H*ε at hf
  linarith only [hAlow, hBn, hf, norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ c.spine)),
    norm_nonneg (q c.spine).label]

end Schauder.Analyticity
