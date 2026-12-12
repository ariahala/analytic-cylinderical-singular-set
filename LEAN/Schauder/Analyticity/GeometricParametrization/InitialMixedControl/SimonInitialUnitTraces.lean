import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedControl
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Boundary traces of the exact unit-dilated Simon fields -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

open private SimonPhysicalSlice.gauge_differentiableAt_center from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The physical spine coordinate corresponding to a point of the unit spine ball. -/
noncomputable def unitTraceSpine (τ : ℝ) (hτ : 0 < τ) (y : ball (0 : Vec n) 1) :
    ball (0 : Vec n) τ :=
  ⟨(τ/16) • y.val, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hy := mem_ball_zero_iff.mp y.property
    nlinarith only [hτ, mul_lt_mul_of_pos_left hy hτ]⟩

private theorem tendsto_unitRadialRescale {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => ρ*r) (𝓝[Ioo 0 1] 0) (𝓝[Ioo 0 ρ] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousAt (fun r : ℝ => ρ*r) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa only [mul_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨mul_pos hρ hr.1, (mul_lt_mul_of_pos_left hr.2 hρ).trans_eq (mul_one _)⟩

/-- The translated center appearing in the unit mixed estimate. -/
noncomputable def SimonPhysicalSlice.unitCenter
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (p : Point n) : Vec d :=
  (τ/16)⁻¹ • (P.gauge (spineRescale 0 (τ/16) p)).1

/-- The link label appearing in the unit mixed estimate. -/
noncomputable def SimonPhysicalSlice.unitLabel
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (p : Point n) :
    ↥(linkDegreeOneSubspace A k) :=
  (P.gauge (spineRescale 0 (τ/16) p)).2

/-- The divided Sobolev height of the exact unit-dilated height. -/
noncomputable def SimonPhysicalSlice.unitDividedSobolevHeight
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (s : ℕ) (p : Point n) : LinkSobolev A s :=
  p.1⁻¹ • ((τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p))

private theorem SimonPhysicalSlice.hasDerivAt_unitCenter_radial
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (y : ball (0 : Vec n) 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t : ℝ => P.unitCenter (t,y.val))
      (fderiv ℝ (Prod.fst ∘ P.gauge) ((τ/16)*r,(unitTraceSpine τ hτ y).val) ((1,0) : Point n)) r := by
  let ρ := τ/16
  let z := unitTraceSpine τ hτ y
  have hρ : 0 < ρ := by positivity
  have ht : ρ*r ∈ Ioo 0 ρ := by
    refine ⟨mul_pos hρ hr.1, ?_⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hr.2 hρ
  let c : SimonAnnularCenter n τ := ⟨(ρ*r,z.val),⟨ht,z.property⟩⟩
  have hP : DifferentiableAt ℝ (Prod.fst ∘ P.gauge) (ρ*r,z.val) :=
    (SimonPhysicalSlice.gauge_differentiableAt_center P c).fst
  have hline : HasDerivAt (fun t : ℝ => ((ρ*t,z.val) : Point n)) ((ρ,0) : Point n) r := by
    simpa only [id_eq,mul_one] using
      ((hasDerivAt_id r).const_mul ρ).prodMk (hasDerivAt_const r z.val)
  have h := (hP.hasFDerivAt.comp_hasDerivAt r hline).const_smul ρ⁻¹
  have hScale : ((ρ,0) : Point n) = ρ • ((1,0) : Point n) := by
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  rw [hScale, map_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] at h
  change HasDerivAt (fun t : ℝ => ρ⁻¹ • (P.gauge (ρ*t,z.val)).1)
    (fderiv ℝ (Prod.fst ∘ P.gauge) (ρ*r,z.val) ((1,0) : Point n)) r at h
  simpa only [SimonPhysicalSlice.unitCenter,spineRescale,zero_add,Function.comp_def,ρ,z,unitTraceSpine] using h

private theorem SimonPhysicalSlice.unitDividedSobolevHeight_eq_radial
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (y : ball (0 : Vec n) 1) (s : ℕ) {r : ℝ} (hr : r ≠ 0) :
    P.unitDividedSobolevHeight s (r,y.val) =
      physicalAngularSobolevSection A hsphere s P.dividedHeight ((τ/16)*r,(unitTraceSpine τ hτ y).val) := by
  let ρ := τ/16
  have hρ : ρ ≠ 0 := (show 0 < ρ by positivity).ne'
  simp only [SimonPhysicalSlice.unitDividedSobolevHeight, SimonPhysicalSlice.sobolevHeight,
    spineRescale, zero_add, unitTraceSpine, smul_smul]
  rw [show r⁻¹ * (ρ⁻¹ * (ρ*r)) = 1 by rw [inv_mul_cancel_left₀ hρ, inv_mul_cancel₀ hr], one_smul]

/-- The four physical spine traces become the four limits of the exact fields
used in the unit mixed estimate. The inverse dilation appears in the center
value and cancels in its radial derivative and in the divided height. -/
theorem SimonPhysicalSlice.unitSpineTraces
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (htr : P.HasSpineTraces χ) (y : ball (0 : Vec n) 1) :
    let z := unitTraceSpine τ hτ y
    Tendsto (fun r : ℝ => P.unitCenter (r,y.val)) (𝓝[Ioo 0 1] 0) (𝓝 ((τ/16)⁻¹ • Φ z.val)) ∧
    Tendsto (deriv (fun r : ℝ => P.unitCenter (r,y.val))) (𝓝[Ioo 0 1] 0) (𝓝 ((q z).center)) ∧
    Tendsto (fun r : ℝ => P.unitLabel (r,y.val)) (𝓝[Ioo 0 1] 0) (𝓝 ((q z).label)) ∧
    ∀ s : ℕ, Tendsto (fun r : ℝ => P.unitDividedSobolevHeight (s+2) (r,y.val))
      (𝓝[Ioo 0 1] 0) (𝓝 (smoothLinkSobolev A hsphere (s+2) (χ z))) := by
  intro z
  let ρ := τ/16
  have hρ : 0 < ρ := by positivity
  have hd := tendsto_unitRadialRescale hρ
  obtain ⟨ha, had, hb, hh⟩ := htr z
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [SimonPhysicalSlice.unitCenter,spineRescale,zero_add,Function.comp_def,ρ,z,unitTraceSpine]
      using (ha.comp hd).const_smul ρ⁻¹
  · refine (had.comp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (P.hasDerivAt_unitCenter_radial hτ y hr).deriv.symm
  · simpa only [SimonPhysicalSlice.unitLabel,spineRescale,zero_add,Function.comp_def,ρ,z,unitTraceSpine]
      using hb.comp hd
  · intro s
    refine ((hh s).comp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (P.unitDividedSobolevHeight_eq_radial hτ y (s+2) hr.1.ne').symm

/-- Extend a unit-cylinder field by prescribing its value on the open spine ball. -/
noncomputable def unitSpineExtension {E : Type*}
    (f : Point n → E) (trace : ball (0 : Vec n) 1 → E) (p : Point n) : E := by
  classical
  exact if h : p.1 = 0 ∧ p.2 ∈ ball (0 : Vec n) 1 then trace ⟨p.2,h.2⟩ else f p

theorem unitSpineExtension_of_radial_ne_zero {E : Type*}
    (f : Point n → E) (trace : ball (0 : Vec n) 1 → E) {p : Point n} (hp : p.1 ≠ 0) :
    unitSpineExtension f trace p = f p := by
  unfold unitSpineExtension
  rw [dite_eq_right (fun h => hp h.1)]

@[simp] theorem unitSpineExtension_at_spine {E : Type*} (f : Point n → E)
    (trace : ball (0 : Vec n) 1 → E) (y : ball (0 : Vec n) 1) :
    unitSpineExtension f trace (0,y.val) = trace y := by
  unfold unitSpineExtension
  rw [dite_eq_left ⟨rfl,y.property⟩]

/-- The actual unit center with its value filled in at the spine. -/
noncomputable def SimonPhysicalSlice.unitCenterExtension
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hτ : 0 < τ) :
    Point n → Vec d :=
  unitSpineExtension P.unitCenter (fun y => (τ/16)⁻¹ • Φ (unitTraceSpine τ hτ y).val)

/-- The radial derivative of the unit center with its frozen trace at the spine. -/
noncomputable def SimonPhysicalSlice.unitCenterRadialDerivativeExtension
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hτ : 0 < τ) :
    Point n → Vec d :=
  unitSpineExtension (fun p => deriv (fun r => P.unitCenter (r,p.2)) p.1)
    (fun y => (q (unitTraceSpine τ hτ y)).center)

/-- The actual unit label with its frozen value at the spine. -/
noncomputable def SimonPhysicalSlice.unitLabelExtension
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hτ : 0 < τ) :
    Point n → ↥(linkDegreeOneSubspace A k) :=
  unitSpineExtension P.unitLabel (fun y => (q (unitTraceSpine τ hτ y)).label)

/-- The divided unit Sobolev height with its frozen value at the spine. -/
noncomputable def SimonPhysicalSlice.unitDividedSobolevHeightExtension
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (χ : ball (0 : Vec n) τ → SmoothNormalSection A) (s : ℕ) :
    Point n → LinkSobolev A s :=
  unitSpineExtension (P.unitDividedSobolevHeight s)
    (fun y => smoothLinkSobolev A hsphere s (χ (unitTraceSpine τ hτ y)))

/-- The filled-in center is differentiable from the right at the spine. Its
one-sided derivative is the frozen coefficient, as for the interior radial limit. -/
theorem SimonPhysicalSlice.hasDerivWithinAt_unitCenterExtension
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (htr : P.HasSpineTraces χ) (y : ball (0 : Vec n) 1) :
    HasDerivWithinAt (fun r : ℝ => P.unitCenterExtension hτ (r,y.val))
      ((q (unitTraceSpine τ hτ y)).center) (Ici 0) 0 := by
  let f (r : ℝ) := P.unitCenterExtension hτ (r,y.val)
  let g (r : ℝ) := P.unitCenter (r,y.val)
  have heq (r : ℝ) (hr : r ≠ 0) : f r = g r :=
    unitSpineExtension_of_radial_ne_zero _ _ hr
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt f (deriv g r) r := by
    have hn : f =ᶠ[𝓝 r] g := by
      filter_upwards [Ioi_mem_nhds hr.1] with t ht using heq t ht.ne'
    have h := P.hasDerivAt_unitCenter_radial hτ y hr
    change HasDerivAt f (deriv (fun t : ℝ => P.unitCenter (t,y.val)) r) r
    rw [h.deriv]
    exact h.congr_of_eventuallyEq hn
  obtain ⟨hA, hD, _, _⟩ := P.unitSpineTraces hτ htr y
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1)
  · intro r hr
    exact (hderiv r hr).differentiableAt.differentiableWithinAt
  · change Tendsto f (𝓝[Ioo 0 1] 0) (𝓝 (f 0))
    have h0 : f 0 = (τ/16)⁻¹ • Φ (unitTraceSpine τ hτ y).val :=
      unitSpineExtension_at_spine _ _ y
    rw [h0]
    refine hA.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (heq r hr.1.ne').symm
  · exact Ioo_mem_nhdsGT zero_lt_one
  · rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    refine hD.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (hderiv r hr).deriv.symm

end Schauder.Analyticity
