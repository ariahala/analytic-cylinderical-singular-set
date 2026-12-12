import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessAnnularOverlap
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice

/-! # Recognition of the chosen Simon normal in an inverse chart -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- Within one common physical uniqueness ball, a root of the actual graph at
the solved gauge has exactly the normal component of the chosen annular slice.
The chartwise smallness and root radii are fixed before the particular Simon
annulus is specified. The chosen slice must itself have root representatives
in that ball. -/
theorem HasSimonGaugeModelGeometry.exists_solvedAnnulus_normal_eq_of_common_root_ball
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv0 : v 0 = 0) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    let Θ := fun z : B × Γ => linkDirection (v z.1) z.2
    let T := fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2
    ∃ ε μ : ℝ, 0 < ε ∧ 0 < μ ∧
      ∀ {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
        {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {R η δ E : ℝ} {c : Point n}
        (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E),
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (witnessHorizontalDomain C j)
          u.horizontal ε) →
        ∀ e ∈ unitAnnulusNormalizedBase n, ‖u.gauge e‖ < ε →
          HasPhysicalAngularRoots Θ T u.horizontal μ e (u.gauge e) (u.normal e) →
          ∀ θ : Γ, ∀ z ∈ ball (unitAnnulusPhysicalModel (e.1, θ, e.2)) μ,
            UnitAnnulusPhysicalIsRoot Θ T u.horizontal (u.gauge e).1 (u.gauge e).2 (e.1, θ, e.2) z →
            z.2.2 = u.normal e θ := by
  intro C B Θ T
  obtain ⟨D, parent, hidx, hCore, hΘ, hT, _⟩ := hgeom
  let G := fun j : Fin D.count => witnessHorizontalDomain (n := n) C (parent j)
  have hModel (θ : Γ) : Θ (0, θ) = θ.val ∧ T (0, θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [hv0, linkPolarNormalTransportAt_zero hsphere θ]
    exact ⟨by simp [linkDirection, hsphere θ], rfl⟩
  obtain ⟨ε, μ, hε, hμ, hUnique⟩ := exists_uniform_unitAnnulusPhysicalIntersectionUniqueness
    D hsphere (1 / 2) 2 1 (by norm_num) Θ T hU h0
    (fun j => hΘ (D.index j)) (fun j => hT (D.index j)) hModel G
    (fun j => isOpen_witnessHorizontalDomain C (parent j)) hCore
  refine ⟨ε, μ, hε, hμ, ?_⟩
  intro chart M Φ b R η δ E c u hu e he hGauge hActual θ z hz hRoot
  have hr : e.1 ∈ Icc (1 / 2 : ℝ) 2 :=
    ⟨(by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans he.1.1.le, he.1.2.le.trans (by norm_num)⟩
  have hy : e.2 ∈ closedBall (0 : Vec n) 1 :=
    closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1) (ball_subset_closedBall he.2)
  have hBase : (e.1, θ, e.2) ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1 :=
    ⟨hr, mem_univ θ, hy⟩
  have hSmall (j : Fin D.count) : UnitAnnulusHorizontalChartSmall A (D.index j) (G j) u.horizontal ε := by
    rw [hidx j]
    exact hu (parent j)
  have ha : ‖(u.gauge e).1‖ < ε := (le_max_left _ _).trans_lt hGauge
  have hb : ‖(u.gauge e).2‖ < ε := (le_max_right _ _).trans_lt hGauge
  obtain ⟨s, angle, hw, hChosen⟩ := hActual θ
  have hEq : z = (s, angle, u.normal e θ) := hUnique _ hBase u.horizontal hSmall
    (u.gauge e).1 (u.gauge e).2 ha hb z hz (s, angle, u.normal e θ) hw hRoot hChosen
  exact congrArg (fun w : UnitAnnulusPhysicalRoot Γ => w.2.2) hEq

end Schauder.Analyticity
