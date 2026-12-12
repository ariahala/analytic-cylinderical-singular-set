import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonModel
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAtlasOrdinaryJets

/-! # Higher comparison at the two normalized physical slices -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 3200000 in
/-- Given the two physical moving-intersection fields, their ordinary reference
jet envelope, and the center and Jacobian estimates on one closed trial ball,
the two moments have unique smooth zeros. Their translation and link labels
and the physical height evaluated at those different labels differ by
`O(a)` in the indicated Hölder norm on the smaller annulus. Constants are
chosen before the two height functions, the size of their difference, and the
radius of the trial ball. -/
theorem exists_physicalNormalizedSliceComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j) (N : ℕ) :
    ∃ Cg Ch : ℝ, 0 ≤ Cg ∧ 0 ≤ Ch ∧
    ∀ {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
      (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a), 0 ≤ a → a ≤ 1 →
      (∀ j p, p ∈ unitAnnulusGaugeComparisonCore P.threshold → ∀ θ : Γ,
        ‖iteratedFDeriv ℝ j (fun w => unitAnnulusRootNormalAt F.root 0 w θ) p‖ ≤ M j ∧
        ‖iteratedFDeriv ℝ j (fun w => unitAnnulusRootNormalAt F.root 1 w θ) p‖ ≤ M j + P.bound j*a) →
      HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F N Cg Ch := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let X := Vec d × B
  let I := unitAnnulusGaugeBaseTrialIso B d n
  let S := unitAnnulusNormalizedBase n
  let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
  let W (j : ℕ) := M j + P.bound j
  let L := ∑ j ∈ Finset.range (N+3), W j
  have hW (j : ℕ) : 0 ≤ W j := add_nonneg (hM j) (P.bound_nonneg j)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => hW j)
  have hWL (j : ℕ) (hj : j ≤ N+2) : W j ≤ L :=
    Finset.single_le_sum (fun i _ => hW i) (Finset.mem_range.mpr (by omega : j < N+3))
  obtain ⟨Cg,Ch,D,hCg,hCh,_,h⟩ := exists_unitAnnulusGaugeZeroPair_holderBound (E := Point n)
    A hsphere k htr (by norm_num : 0 < (3/4:ℝ)) N L hL
  refine ⟨max Cg D,Ch,hCg.trans (le_max_left _ _),hCh,?_⟩
  intro h₀ h₁ a F ha ha₁ hOrd
  obtain ⟨f₀,f₁,hs₀,hs₁,heval,hΔ,habs⟩ := F.exists_continuousNormals I ha
  refine ⟨f₀,f₁,heval,?_⟩
  intro R γ hR hRP hγ hγ₁ hc hj
  have hcore (e : Point n) (he : e ∈ S) (z : X) (hz : z ∈ closedBall 0 R) :
      I (e,z) ∈ unitAnnulusGaugeComparisonCore P.threshold := by
    have hz' : max ‖z.1‖ ‖z.2‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have he' : e.1 ∈ Ioo (3/4:ℝ) (3/2) ∧ e.2 ∈ ball 0 (1/2) := he
    exact ⟨mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (hz'.trans hRP)),
      mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans (hz'.trans hRP)),
      ⟨he'.1.1.le,he'.1.2.le⟩,ball_subset_closedBall he'.2⟩
  have hint (e : Point n) (he : e ∈ S) (z : X) (hz : z ∈ closedBall 0 R) :=
    unitAnnulusGaugeComparisonCore_subset_interior P.threshold_pos (hcore e he z hz)
  have hU := (isOpen_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) P.threshold).preimage I.continuous
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hconv : Convex ℝ S := (convex_Ioo _ _).prod (convex_ball _ _)
  obtain ⟨g₀,g₁,hs₀',hs₁',hr,hu,hg,hh,habsG⟩ := h f₀ f₁ Prod.fst hS hconv hR ha ha₁ hγ hγ₁
    (fun e he => he.1.1.le) (fun e he z hz =>
      ⟨hs₀.contDiffAt (hU.mem_nhds (hint e he z hz)),hs₁.contDiffAt (hU.mem_nhds (hint e he z hz))⟩)
    hc hj (by
      intro e he z hz j hj'
      have hz' := ball_subset_closedBall hz
      have hi := hint e he z hz'
      have ho := habs j (e,z) hi (hM j) (add_nonneg (hM j) (mul_nonneg (P.bound_nonneg j) ha))
        (hOrd j _ (hcore e he z hz'))
      have hw := hWL j hj'
      have hB : P.bound j ≤ L := (le_add_of_nonneg_left (hM j)).trans hw
      exact ⟨ho.1.trans ((le_add_of_nonneg_right (P.bound_nonneg j)).trans hw),
        ho.2.trans ((add_le_add (le_refl (M j)) (mul_le_of_le_one_right (P.bound_nonneg j) ha₁)).trans hw),
        (hΔ j (e,z) hi).trans (mul_le_mul_of_nonneg_right hB ha)⟩)
  have hCg' := mul_le_mul_of_nonneg_right (le_max_left Cg D) ha
  refine ⟨g₀,g₁,hs₀',hs₁',hr,hu,⟨fun j hj e he => (hg.1 j hj e he).trans hCg',
    fun e he w hw => (hg.2 e he w hw).trans
      (mul_le_mul_of_nonneg_right hCg' (Real.rpow_nonneg dist_nonneg _))⟩,hh,?_⟩
  intro e he j hj hj'
  exact ⟨((habsG e he j hj hj').1).trans (le_max_right _ _),
    ((habsG e he j hj hj').2).trans (le_max_right _ _)⟩

end

end Schauder.Analyticity
