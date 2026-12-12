import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

/-! # Pointwise smallness of the finite-dimensional slice coordinates -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

open private norm_le_of_physicalAnnularHolderNorm_le_at
  SimonPhysicalSlice.gauge_differentiableAt_center from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option cleanup.letToHave false in
/-- The center divided by the radius, after subtracting the spine graph, and
the actual label satisfy the finite-dimensional part of the slice-smallness
bound. The radial derivative bound integrates up to the spine trace. -/
theorem SimonPhysicalSlice.gaugeSmallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε))
    (y : ball (0 : Vec n) τ) {r : ℝ} (hr : r ∈ Ioo 0 (τ/16)) :
    ‖(P.gauge (r,y.val)).1 - Φ y.val‖ / r + ‖(P.gauge (r,y.val)).2‖ ≤ (H+2*C)*ε := by
  have htPow {t : ℝ} (ht : t ∈ Ioo 0 (τ/16)) : t ^ σ ≤ 1 :=
    Real.rpow_le_one ht.1.le (by linarith only [ht.2,hτ₁]) hσ
  have hD (t : ℝ) (ht : t ∈ Ioo 0 (τ/16)) :
      DifferentiableAt ℝ (Prod.fst ∘ P.gauge) (t,y.val) :=
    (SimonPhysicalSlice.gauge_differentiableAt_center P ⟨(t,y.val),⟨ht,y.property⟩⟩).fst
  have hrad (t : ℝ) (ht : t ∈ Ioo 0 (τ/16)) :
      ‖fderiv ℝ (Prod.fst ∘ P.gauge) (t,y.val) ((1,0) : Point n)‖ ≤ C*ε + ‖(q y).center‖ := by
    let c : SimonAnnularCenter n τ := ⟨(t,y.val),⟨ht,y.property⟩⟩
    have hm : 0 ≤ (C*ε)*t^σ := mul_nonneg (mul_nonneg hC hε) (Real.rpow_nonneg ht.1.le _)
    have h := (P.gauge_estimate c 0 le_rfl (by norm_num)).radialCenterDerivative_sub_le
      ht.1 hm (hD t ht)
    have he : c.spine = y := Subtype.ext rfl
    rw [he] at h
    let a := fderiv ℝ (Prod.fst ∘ P.gauge) (t,y.val) ((1,0) : Point n)
    change ‖a - (q y).center‖ ≤ _ at h
    calc
      ‖a‖ = ‖a - (q y).center + (q y).center‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - (q y).center‖ + ‖(q y).center‖ := norm_add_le _ _
      _ ≤ C*ε + ‖(q y).center‖ :=
        add_le_add (h.trans (mul_le_of_le_one_right (mul_nonneg hC hε) (htPow ht))) le_rfl
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 (τ/16)) :
      HasDerivAt (fun u : ℝ => (P.gauge (u,y.val)).1)
        (fderiv ℝ (Prod.fst ∘ P.gauge) (t,y.val) ((1,0) : Point n)) t := by
    have hline : HasDerivAt (fun u : ℝ => ((u,y.val) : Point n)) ((1,0) : Point n) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y.val)
    exact (hD t ht).hasFDerivAt.comp_hasDerivAt t hline
  have hcenter := norm_sub_le_mul_of_radialTrace hr (P.center_radial_trace y.property)
    (fun t ht => (hderiv t ht).differentiableAt)
    (fun t ht => by rw [(hderiv t ht).deriv]; exact hrad t ht)
  have hcenter' := (div_le_iff₀ hr.1).mpr hcenter
  let c : SimonAnnularCenter n τ := ⟨(r,y.val),⟨hr,y.property⟩⟩
  have hp : c.val ∈ physicalAnnularBaseBall c.val :=
    mem_ball_self (div_pos hr.1 (by norm_num))
  have hm : 0 ≤ (C*ε)*r^σ := mul_nonneg (mul_nonneg hC hε) (Real.rpow_nonneg hr.1.le _)
  have hb := (P.gauge_estimate c 0 le_rfl (by norm_num)).2 0 (Nat.zero_le 2)
  have hlabelRaw := norm_le_of_physicalAnnularHolderNorm_le_at hm hb hp
  have hlabelSub : ‖(P.gauge (r,y.val)).2 - (q y).label‖ ≤ (C*ε)*r^σ := by
    simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero, c, SimonAnnularCenter.spine] using hlabelRaw
  have hlabel : ‖(P.gauge (r,y.val)).2‖ ≤ C*ε + ‖(q y).label‖ := by
    calc
      _ = ‖(P.gauge (r,y.val)).2 - (q y).label + (q y).label‖ := by rw [sub_add_cancel]
      _ ≤ ‖(P.gauge (r,y.val)).2 - (q y).label‖ + ‖(q y).label‖ := norm_add_le _ _
      _ ≤ _ :=
        add_le_add (hlabelSub.trans (mul_le_of_le_one_right (mul_nonneg hC hε) (htPow hr))) le_rfl
  have hf := hfrozen.1 y
  linarith only [hcenter', hlabel, hf, norm_nonneg (fderiv ℝ Φ y.val),
    norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ y))]

end Schauder.Analyticity
