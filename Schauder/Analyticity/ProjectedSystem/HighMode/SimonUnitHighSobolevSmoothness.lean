import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevSmoothCharts
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceJointSmooth

/-! # Smoothness of the actual high unit field in every angular Sobolev order -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

open private SimonPhysicalSlice.unitDividedSobolevHeight_eq_radial from
  Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces
open private contDiff_spineRescale from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularRescaling

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε r C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Joint angular chart smoothness of the physical slice gives smoothness
of its divided height valued in any fixed angular Sobolev space. -/
theorem SimonPhysicalSlice.physicalDividedSobolevHeight_contDiffOn
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q)
    (hτ : 0 < τ) (s : ℕ) :
    ContDiffOn ℝ ∞ (physicalAngularSobolevSection A hsphere s P.dividedHeight) (cylinder n (τ/16)) := by
  let S := cylinder n (τ/16)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hbase : ContDiffOn ℝ ∞ P.dividedHeight S := by
    intro p hp
    exact (contDiffAt_fst.inv hp.1.1.ne').contDiffWithinAt.smul
      ((P.height_smooth.mono (cylinder_subset_simonAnnularBaseBalls hτ)) p hp)
  refine contDiffOn_physicalAngularSobolevSection_of_jointSmooth hsphere hS
    (fun p hp => hp.1.1.ne') hbase ?_ ?_ s
  · intro p hp ξ
    have hτ' : τ/16 ≤ τ := by linarith only [hτ]
    let c : SimonAnnularCenter n τ := ⟨p,hp.1,ball_subset_ball hτ' hp.2⟩
    obtain ⟨raw,_,hRaw⟩ := P.realizes c
    let e : Point n := (1,0)
    have he : e ∈ ball ((1,0) : Point n) (1/8) := mem_ball_self (by norm_num)
    obtain ⟨_,z,_,hZ,hN⟩ := hRaw e he
    have hV : z.normal ξ ∈ sphericalNormalFiber Γ ξ := (hN.1 ξ).2.1
    rw [hZ] at hV
    simpa only [SimonPhysicalSlice.dividedHeight,annularRescaledHeight,spineRescale,c,e,
      mul_one,smul_zero,add_zero,Prod.mk.eta] using hV
  · intro i
    exact (P.dividedHeight_chart_smooth i).mono (prod_mono (cylinder_subset_simonAnnularBaseBalls hτ) Subset.rfl)

/-- The actual divided unit Sobolev height is jointly smooth in the radial
and spine variables at positive radius, in every angular Sobolev order. -/
theorem SimonPhysicalSlice.unitDividedSobolevHeight_contDiffOn_of_physicalSlice
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q)
    (hτ : 0 < τ) (s : ℕ) {R : ℝ} (hR₁ : R ≤ 1) :
    ContDiffOn ℝ ∞ (P.unitDividedSobolevHeight s) (cylinder n R) := by
  let ρ := τ/16
  have hρ : 0 < ρ := by positivity
  have hfit : ‖(0 : Vec n)‖ + ρ*R ≤ ρ := by
    simpa only [norm_zero,zero_add,mul_one] using mul_le_mul_of_nonneg_left hR₁ hρ.le
  have h := (P.physicalDividedSobolevHeight_contDiffOn hτ s).comp
    (contDiff_spineRescale 0 ρ ∞).contDiffOn (mapsTo_spineRescale_cylinder 0 hρ hfit)
  refine h.congr ?_
  rintro ⟨t,y⟩ hp
  let z : ball (0 : Vec n) 1 := ⟨y,ball_subset_ball hR₁ hp.2⟩
  change P.unitDividedSobolevHeight s (t,y) =
    physicalAngularSobolevSection A hsphere s P.dividedHeight (spineRescale 0 ρ (t,y))
  simpa only [spineRescale,zero_add,unitTraceSpine,z,ρ] using
    SimonPhysicalSlice.unitDividedSobolevHeight_eq_radial P hτ z s hp.1.1.ne'

/-- Restriction of joint unit smoothness to any fixed positive radial slice. -/
theorem SimonPhysicalSlice.unitDividedSobolevHeight_contDiffOn_fixedRadius_of_physicalSlice
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q)
    (hτ : 0 < τ) (s : ℕ) {R : ℝ} (hR₁ : R ≤ 1) :
    ∀ t ∈ Ioo (0 : ℝ) R,
      ContDiffOn ℝ ∞ (fun y => P.unitDividedSobolevHeight s (t,y)) (ball 0 R) := by
  intro t ht
  have hLine : ContDiff ℝ ∞ (fun y : Vec n => (t,y)) := contDiff_const.prodMk contDiff_id
  exact (P.unitDividedSobolevHeight_contDiffOn_of_physicalSlice hτ s hR₁).comp
    hLine.contDiffOn (fun _ hy => ⟨ht,hy⟩)

end Schauder.Analyticity
