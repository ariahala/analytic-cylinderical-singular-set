import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceMixedChartComparison
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessAnnularOverlap

/-! # Joint angular and base smoothness of the actual annular roots -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The single mixed-chart IFT solves the angular and base variables
simultaneously. Changing angular coordinates propagates its joint smoothness
from the finite covering balls to every chart in the link atlas. -/
theorem UnitSliceMixedChartJetComparison.contDiffOn_normal_chart [CompactSpace Γ]
    {D : AnnularChartCover A} {v₀ v₁ : Point n → C(Γ,Vec d)} {K : ℕ → ℝ} {a : ℝ}
    (h : UnitSliceMixedChartJetComparison D v₀ v₁ K a) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => v₁ z.1 (A.param i z.2))
      (unitAnnulusNormalizedBase n ×ˢ (A.param i).source) := by
  apply contDiffOn_infty.mpr
  intro m z hz
  obtain ⟨b,p,hp,heq⟩ := D.covers (A.param i z.2)
  have hps := (D.good b).2 (closedBall_subset_closedBall (by linarith only [(D.good b).1]) (ball_subset_closedBall hp))
  let X := A.param i
  let Y := A.param (D.index b)
  have ht : X z.2 ∈ Y.target := heq ▸ Y.map_source hps
  have hσ : ContDiffAt ℝ m (fun w => Y.symm (X w)) z.2 := A.contDiffAt_transition hz.2 ht m
  have hp' : Y.symm (X z.2) = p := by rw [← heq,Y.left_inv hps]
  let T (w : Point n × Vec l) := (w.1,Y.symm (X w.2))
  have hT : ContDiffAt ℝ m T z := contDiffAt_fst.prodMk (hσ.comp z contDiffAt_snd)
  have hmix := ((h z.1 hz.1 b p (ball_subset_closedBall hp)).2.1).of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)
  have hcomp : ContDiffAt ℝ m (fun w : Point n × Vec l => v₁ w.1 (Y w.2)) (T z) := by
    simpa only [T,hp'] using hmix
  apply ((hcomp.comp z hT).congr_of_eventuallyEq ?_).contDiffWithinAt
  have hn : ∀ᶠ w : Point n × Vec l in 𝓝 z, X w.2 ∈ Y.target :=
    ((X.continuousAt hz.2).comp continuousAt_snd) (Y.open_target.mem_nhds ht)
  filter_upwards [hn] with w hw
  change v₁ w.1 (X w.2) = v₁ w.1 (Y (Y.symm (X w.2)))
  rw [Y.right_inv hw]

/-- Isotropic rescaling and agreement with each local height preserve joint
base/angular smoothness on the full union of physical comparison balls. -/
theorem contDiffOn_glued_physicalHeight_chart [CompactSpace Γ] {ι : Type*} (c : ι → Point n)
    (hc : ∀ i, 0 < (c i).1) (v : ι → Point n → C(Γ,Vec d)) (V : Point n → C(Γ,Vec d))
    (hV : ∀ i, EqOn V (physicalAnnularHeight (c i) (v i)) (physicalAnnularBaseBall (c i)))
    (j : Fin A.count)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => v i z.1 (A.param j z.2))
      (unitAnnulusNormalizedBase n ×ˢ (A.param j).source)) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => V z.1 (A.param j z.2))
      ((⋃ i, physicalAnnularBaseBall (c i)) ×ˢ (A.param j).source) := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
  let T (w : Point n × Vec l) := (physicalAnnularCoordinates (c i) w.1,w.2)
  have hT : ContDiff ℝ ∞ T := by
    have hs : ContDiff ℝ ∞ (physicalAnnularCoordinates (c i)) := by
      simp only [funext (physicalAnnularCoordinates_eq (c i))]
      fun_prop
    exact (hs.comp contDiff_fst).prodMk contDiff_snd
  have hbase := closedBall_subset_unitAnnulusNormalizedBase n
    (ball_subset_closedBall (physicalAnnularCoordinates_mem_unitBall (hc i) hi))
  have hprod : IsOpen (unitAnnulusNormalizedBase n ×ˢ (A.param j).source) :=
    (isOpen_Ioo.prod isOpen_ball).prod (A.param j).open_source
  have hzT : T z ∈ unitAnnulusNormalizedBase n ×ˢ (A.param j).source := ⟨hbase,hz.2⟩
  have h := ((hv i).contDiffAt (hprod.mem_nhds hzT)).comp z hT.contDiffAt
  apply ((h.const_smul ((c i).1)).congr_of_eventuallyEq ?_).contDiffWithinAt
  have hn : ∀ᶠ w : Point n × Vec l in 𝓝 z, w.1 ∈ physicalAnnularBaseBall (c i) :=
    continuousAt_fst (isOpen_ball.mem_nhds hi)
  filter_upwards [hn] with w hw
  exact congrArg (fun f : C(Γ,Vec d) => f (A.param j w.2)) (hV i hw)

end Schauder.Analyticity
