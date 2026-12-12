import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalGaugeSmallness

/-! # Joint continuity of the extended center on the unit spine -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {n : ℕ}

/-- The positive unit cylinder with its open spine face adjoined. -/
noncomputable def unitCylinderWithSpine (n : ℕ) : Set (Point n) :=
  Ico 0 1 ×ˢ ball 0 1

/-- A continuous boundary value and a uniform radial error give joint
continuity across the spine face. -/
theorem continuousOn_unitSpineExtension_of_radialError
    {E : Type*} [NormedAddCommGroup E]
    {f : Point n → E} {g : Vec n → E} {D : ℝ}
    (hf : ContinuousOn f (cylinder n 1)) (hg : ContinuousOn g (ball 0 1))
    (herror : ∀ p ∈ cylinder n 1, ‖f p - g p.2‖ ≤ D*p.1) :
    ContinuousOn (unitSpineExtension f (fun y => g y.val)) (unitCylinderWithSpine n) := by
  let S := unitCylinderWithSpine n
  let F := unitSpineExtension f (fun y : ball (0 : Vec n) 1 => g y.val)
  have hFg (p : Point n) (hp : p ∈ S) (h₀ : p.1 = 0) : F p = g p.2 := by
    simp only [F, unitSpineExtension, dite_eq_left (And.intro h₀ hp.2)]
  intro p hp
  change ContinuousWithinAt F S p
  by_cases h₀ : p.1 = 0
  · have hG : ContinuousOn (fun p : Point n => g p.2) S :=
      hg.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have hsub : Tendsto (fun x : Point n => F x - g x.2) (𝓝[S] p) (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      refine squeeze_zero' (g := fun x : Point n => D*x.1)
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        by_cases hz : x.1 = 0
        · rw [hFg x hx hz, sub_self, norm_zero, hz, mul_zero]
        · have hx' : x ∈ cylinder n 1 := ⟨⟨lt_of_le_of_ne hx.1.1 (Ne.symm hz),hx.1.2⟩,hx.2⟩
          rw [show F x = f x from unitSpineExtension_of_radial_ne_zero _ _ hz]
          exact herror x hx'
      · have ht : ContinuousWithinAt (fun p : Point n => D*p.1) S p :=
          (continuous_const.mul continuous_fst).continuousWithinAt
        change Tendsto (fun x : Point n => D*x.1) (𝓝[S] p) (𝓝 (D*p.1)) at ht
        simpa only [h₀, mul_zero] using ht
    change Tendsto F (𝓝[S] p) (𝓝 (F p))
    rw [hFg p hp h₀]
    simpa only [sub_add_cancel,zero_add] using hsub.add (hG p hp)
  · have hpos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm h₀)
    have hp' : p ∈ cylinder n 1 := ⟨⟨hpos,hp.1.2⟩,hp.2⟩
    have ho : IsOpen (cylinder n (1 : ℝ)) := isOpen_Ioo.prod isOpen_ball
    have hNear : F =ᶠ[𝓝 p] f := by
      filter_upwards [(continuous_fst.continuousAt : ContinuousAt (Prod.fst : Point n → ℝ) p)
        (Ioi_mem_nhds hpos)] with x hx
      exact unitSpineExtension_of_radial_ne_zero _ _ hx.ne'
    exact ((hf.continuousAt (ho.mem_nhds hp')).congr hNear.symm).continuousWithinAt

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The filled-in unit center is jointly continuous up to the spine face.
The radial estimate is uniform over the axial variable. -/
theorem SimonPhysicalSlice.unitCenterExtension_continuousOn
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {K : ℝ} (hd : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε)) :
    ContinuousOn (P.unitCenterExtension hτ) (unitCylinderWithSpine n) := by
  let ρ := τ/16
  have hρ : 0 < ρ := by positivity
  let g := fun y : Vec n => ρ⁻¹ • Φ (ρ • y)
  have hg : ContinuousOn g (ball (0 : Vec n) 1) := by
    have hm : MapsTo (fun y : Vec n => ρ • y) (ball 0 1) (ball 0 (2*τ)) := by
      intro y hy
      have hy' := (unitTraceSpine τ hτ ⟨y,hy⟩).property
      exact ball_subset_ball (show τ ≤ 2*τ by linarith only [hτ]) hy'
    exact (hd.graph_c1.continuousOn.comp (continuous_const_smul ρ).continuousOn hm).const_smul ρ⁻¹
  have hf : ContinuousOn P.unitCenter (cylinder n 1) := by
    have hgauge := (P.unitFields_contDiffOn hτ).2.1.continuousOn
    exact hgauge.mono (prod_mono (Ioo_subset_Ioo le_rfl (by norm_num))
      (ball_subset_ball (by norm_num)))
  change ContinuousOn (unitSpineExtension P.unitCenter (fun y => g y.val)) _
  apply continuousOn_unitSpineExtension_of_radialError (D := (H+2*C)*ε) hf hg
  intro p hp
  let z := unitTraceSpine τ hτ ⟨p.2,hp.2⟩
  have hr : ρ*p.1 ∈ Ioo 0 (τ/16) := ⟨mul_pos hρ hp.1.1,
    (mul_lt_mul_of_pos_left hp.1.2 hρ).trans_eq (mul_one _)⟩
  have h := P.gaugeSmallness hτ₁ hσ hε hC hfrozen z hr
  have hA : ‖(P.gauge (ρ*p.1,z.val)).1 - Φ z.val‖ ≤ ((H+2*C)*ε)*(ρ*p.1) :=
    (div_le_iff₀ hr.1).mp ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
  simp only [SimonPhysicalSlice.unitCenter, spineRescale, zero_add, g]
  change ‖ρ⁻¹ • (P.gauge (ρ*p.1,z.val)).1 - ρ⁻¹ • Φ z.val‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  calc
    _ ≤ ρ⁻¹ * (((H+2*C)*ε)*(ρ*p.1)) :=
      mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hρ.le)
    _ = _ := by field_simp

end Schauder.Analyticity
