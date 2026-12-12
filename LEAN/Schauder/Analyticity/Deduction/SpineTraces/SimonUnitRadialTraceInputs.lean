import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces

/-! # Fixed-radius smoothness and radial limits of the actual unit fields -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε r C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option maxHeartbeats 650000 in
/-- At each positive radius in the smaller cylinder, the actual center, its
interior radial derivative, and the actual label are smooth in the spine
variable. The radial derivative is evaluation of the full differential on
the radial unit vector. -/
theorem SimonPhysicalSlice.unitLowFields_contDiffOn_fixedRadius
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q) (hτ : 0 < τ)
    {R : ℝ} (hR₁ : R ≤ 1) :
    ∀ t ∈ Ioo (0 : ℝ) R,
      ContDiffOn ℝ ∞ (fun y => P.unitCenter (t,y)) (ball 0 R) ∧
      ContDiffOn ℝ ∞ (fun y => deriv (fun z => P.unitCenter (z,y)) t) (ball 0 R) ∧
      ContDiffOn ℝ ∞ (fun y => P.unitLabel (t,y)) (ball 0 R) := by
  let S := cylinder n (17/16)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  obtain ⟨_,hCenter,hLabel⟩ := P.unitFields_contDiffOn hτ
  have hA : ContDiffOn ℝ ∞ P.unitCenter S := hCenter
  have hB : ContDiffOn ℝ ∞ P.unitLabel S := hLabel
  have hD : ContDiffOn ℝ ∞ (fun p : Point n => fderiv ℝ P.unitCenter p ((1,0) : Point n)) S :=
    (hA.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hDr : ContDiffOn ℝ ∞ (fun p : Point n => deriv (fun z => P.unitCenter (z,p.2)) p.1) S := by
    refine hD.congr ?_
    intro p hp
    have hline : HasDerivAt (fun z : ℝ => (z,p.2)) ((1,0) : Point n) p.1 := by
      simpa only [id_eq] using ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hDiff := ((hA.contDiffAt (hS.mem_nhds hp)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
    have h := hDiff.comp_hasDerivAt p.1 hline
    exact h.deriv
  intro t ht
  have hR : R ≤ 17/16 := hR₁.trans (by norm_num)
  have hmap : MapsTo (fun y : Vec n => (t,y)) (ball 0 R) S :=
    fun y hy => ⟨⟨ht.1,ht.2.trans_le hR⟩,ball_subset_ball hR hy⟩
  have hline : ContDiffOn ℝ ∞ (fun y : Vec n => (t,y)) (ball 0 R) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hAt := hA.comp hline hmap
  have hDt := hDr.comp hline hmap
  have hBt := hB.comp hline hmap
  exact ⟨hAt,hDt,hBt⟩

/-- Every-order Sobolev smoothness of the undivided unit high field on a
fixed-radius slice also gives smoothness of its divided field there. -/
theorem SimonPhysicalSlice.unitDividedSobolevHeight_contDiffOn_fixedRadius
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q)
    (s : ℕ) {R : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) R, ContDiffOn ℝ ∞
      (fun y => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) (t,y))) (ball 0 R)) :
    ∀ t ∈ Ioo (0 : ℝ) R, ContDiffOn ℝ ∞
      (fun y => P.unitDividedSobolevHeight s (t,y)) (ball 0 R) := by
  intro t ht
  exact (h t ht).const_smul t⁻¹

/-- On each smaller unit spine ball the actual interior radial slices have
the prescribed four unit spine extensions as pointwise limits. The positive
radial filter is the one for the same smaller radius. -/
theorem SimonPhysicalSlice.unitSpineTraceLimits_on_subcylinder
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A} (htr : P.HasSpineTraces χ)
    {R : ℝ} (hR₁ : R ≤ 1) (y : Vec n) (hy : y ∈ ball 0 R) :
    Tendsto (fun t : ℝ => P.unitCenter (t,y)) (𝓝[Ioo 0 R] 0) (𝓝 (P.unitCenterExtension hτ (0,y))) ∧
    Tendsto (deriv (fun t : ℝ => P.unitCenter (t,y))) (𝓝[Ioo 0 R] 0)
      (𝓝 (P.unitCenterRadialDerivativeExtension hτ (0,y))) ∧
    Tendsto (fun t : ℝ => P.unitLabel (t,y)) (𝓝[Ioo 0 R] 0) (𝓝 (P.unitLabelExtension hτ (0,y))) ∧
    ∀ s : ℕ, 2 ≤ s → Tendsto (fun t : ℝ => P.unitDividedSobolevHeight s (t,y)) (𝓝[Ioo 0 R] 0)
      (𝓝 (P.unitDividedSobolevHeightExtension hτ χ s (0,y))) := by
  let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hy⟩
  have hf : 𝓝[Ioo (0 : ℝ) R] 0 ≤ 𝓝[Ioo (0 : ℝ) 1] 0 :=
    nhdsWithin_mono _ (Ioo_subset_Ioo_right hR₁)
  obtain ⟨hA,hD,hB,hH⟩ := P.unitSpineTraces hτ htr z
  refine ⟨?_,?_,?_,?_⟩
  · change Tendsto _ _ (𝓝 (P.unitCenterExtension hτ (0,z.val)))
    rw [SimonPhysicalSlice.unitCenterExtension,unitSpineExtension_at_spine]
    exact hA.mono_left hf
  · change Tendsto _ _ (𝓝 (P.unitCenterRadialDerivativeExtension hτ (0,z.val)))
    rw [SimonPhysicalSlice.unitCenterRadialDerivativeExtension,unitSpineExtension_at_spine]
    exact hD.mono_left hf
  · change Tendsto _ _ (𝓝 (P.unitLabelExtension hτ (0,z.val)))
    rw [SimonPhysicalSlice.unitLabelExtension,unitSpineExtension_at_spine]
    exact hB.mono_left hf
  · intro s hs
    change Tendsto _ _ (𝓝 (P.unitDividedSobolevHeightExtension hτ χ s (0,z.val)))
    rw [SimonPhysicalSlice.unitDividedSobolevHeightExtension,unitSpineExtension_at_spine]
    have h := hH (s-2)
    rw [Nat.sub_add_cancel hs] at h
    exact h.mono_left hf

end Schauder.Analyticity
