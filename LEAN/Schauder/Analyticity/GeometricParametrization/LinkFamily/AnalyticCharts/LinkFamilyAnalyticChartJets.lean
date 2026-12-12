import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.AnalyticLinkFamily
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Analytic link jets on arbitrary compact subcharts -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff NNReal Topology

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem transition_jet_bound (i j : Fin A.count) {K L : Set (Vec l)}
    (hK : IsCompact K) (hL : IsCompact L) (hKi : K ⊆ (A.param i).source)
    (hLj : L ⊆ (A.param j).source) (m : ℕ) :
    ∃ B : ℝ, ∀ {p q : Vec l}, p ∈ K → q ∈ L → (A.param j) q = (A.param i) p →
      ‖iteratedFDeriv ℝ m (fun z => (A.param j).symm ((A.param i) z)) p‖ ≤ B := by
  let x := A.param i
  let y := A.param j
  let S := K ∩ x ⁻¹' (y '' L)
  let τ := fun z => y.symm (x z)
  have hImage : IsCompact (y '' L) := hL.image_of_continuousOn (y.continuousOn.mono hLj)
  have hClosed : IsClosed S :=
    (x.continuousOn.mono hKi).preimage_isClosed_of_isClosed hK.isClosed hImage.isClosed
  have hS : IsCompact S := hK.of_isClosed_subset hClosed inter_subset_left
  have hCont : ContinuousOn (iteratedFDeriv ℝ m τ) S := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hp.2
    have ht : x p ∈ y.target := hpq ▸ y.map_source (hLj hq)
    have hτ : ContDiffAt ℝ m τ p := A.contDiffAt_transition (hKi hp.1) ht m
    exact (hτ.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hCont
  exact ⟨B, fun hp hq he => hB _ ⟨hp, ⟨_, hq, he⟩⟩⟩

private def higherHeightInChart (C : AnnularChartCover A) (hα : α ≤ 1) (n : ℕ)
    (i : Fin A.count) (W : linkNormalChartHolderSpace C (2 + n) α) (p : Vec l) : Vec d :=
  (holderHeightSection C (linkHigherHolderHeightInclusionL C hα n W) (A.param i p)).val

set_option maxHeartbeats 1600000 in
private theorem exists_chart_jet_bound_of_higherHolder (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K)
    (hsource : K ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (W : linkNormalChartHolderSpace C (2 + n) α) {p : Vec l}, p ∈ K →
      ContDiffAt ℝ n (higherHeightInChart C hα n i W) p ∧
        ‖iteratedFDeriv ℝ n (higherHeightInChart C hα n i W) p‖ ≤ B * ‖W‖ := by
  let S (j : Fin C.count) := closedBall (C.center j) (C.radius j)
  have hSsrc (j : Fin C.count) : S j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  have hSopen (j : Fin C.count) : S j ⊆ (C.heightChartOpens j : Set (Vec l)) :=
    closedBall_subset_ball (by linarith only [(C.good j).1])
  have htrans (j : Fin C.count) (m : Fin (n + 1)) :=
    transition_jet_bound i (C.index j) hK (isCompact_closedBall (C.center j) (C.radius j))
      hsource (hSsrc j) m.val
  choose D hD using htrans
  obtain ⟨Dmax, hDmax⟩ := Finite.bddAbove_range (fun z : Fin C.count × Fin (n + 1) => D z.1 z.2)
  let E := max 1 Dmax
  have hE : 1 ≤ E := le_max_left _ _
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  refine ⟨(n.factorial : ℝ) * E ^ n, by positivity, ?_⟩
  intro W p hp
  let x := A.param i
  obtain ⟨j, q, hq, heq⟩ := C.covers (x p)
  let y := A.param (C.index j)
  let τ := fun z => y.symm (x z)
  let Ω := C.heightChartOpens j
  let O := x.source ∩ x ⁻¹' y.target
  let T := O ∩ τ ⁻¹' (Ω : Set (Vec l))
  have hqS : q ∈ S j := ball_subset_closedBall hq
  have hqsrc : q ∈ y.source := hSsrc j hqS
  have ht : x p ∈ y.target := heq ▸ y.map_source hqsrc
  have hpO : p ∈ O := ⟨hsource hp, ht⟩
  have hO : IsOpen O := x.isOpen_inter_preimage y.open_target
  have hτ : ContDiffOn ℝ n τ O := fun z hz =>
    (A.contDiffAt_transition hz.1 hz.2 n).contDiffWithinAt
  have hτp : τ p = q := by
    change y.symm (x p) = q
    rw [← heq, y.left_inv hqsrc]
  have hpT : p ∈ T := ⟨hpO, show τ p ∈ Ω from hτp.symm ▸ hSopen j hqS⟩
  have hT : IsOpen T := hτ.continuousOn.isOpen_inter_preimage hO Ω.isOpen
  have hmap : MapsTo τ T Ω := fun _ hz => hz.2
  let g := higherHeightInChart C hα n (C.index j) W
  let f := higherHeightInChart C hα n i W
  have hg (z : Ω) : g z = W.val j z :=
    holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα n W j z
  have hgDiff : ContDiffOn ℝ n g Ω :=
    ((W.val j).contDiffOn hg).of_le (by exact_mod_cast (show n ≤ 2 + n by omega))
  have he : f =ᶠ[𝓝 p] g ∘ τ := by
    filter_upwards [hO.mem_nhds hpO] with z hz
    change (holderHeightSection C _ (x z)).val =
      (holderHeightSection C _ (y (y.symm (x z)))).val
    rw [y.right_inv hz.2]
  refine ⟨(((hgDiff.comp (hτ.mono inter_subset_left) hmap).contDiffAt
    (hT.mem_nhds hpT)).congr_of_eventuallyEq he), ?_⟩
  have houter (m : ℕ) (hm : m ≤ n) : ‖iteratedFDerivWithin ℝ m g Ω (τ p)‖ ≤ ‖W‖ := by
    rw [iteratedFDerivWithin_of_isOpen m Ω.isOpen (hmap hpT), hτp]
    exact ((W.val j).norm_iteratedFDeriv_apply_le hg
      (show m ≤ 2 + n by omega) ⟨q, hSopen j hqS⟩).trans (norm_le_pi_norm W.val j)
  have hinner (m : ℕ) (hm₀ : 1 ≤ m) (hm : m ≤ n) :
      ‖iteratedFDerivWithin ℝ m τ T p‖ ≤ E ^ m := by
    rw [iteratedFDerivWithin_of_isOpen m hT hpT]
    let a : Fin (n + 1) := ⟨m, by omega⟩
    exact (hD j a hp hqS heq).trans
      ((hDmax (mem_range_self (j, a))).trans
        ((le_max_right _ _).trans (le_self_pow₀ hE (by omega))))
  have hcomp := norm_iteratedFDerivWithin_comp_le (n := n) (N := (n : ℕ∞ω))
    hgDiff (hτ.mono inter_subset_left) le_rfl Ω.isOpen.uniqueDiffOn hT.uniqueDiffOn
    hmap hpT houter hinner
  change ‖iteratedFDeriv ℝ n f p‖ ≤ _
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen _ hT hpT]
  exact hcomp.trans_eq (mul_right_comm _ _ _)

private theorem holderHeightSection_add (C : AnnularChartCover A)
    (W V : linkNormalHolderHeightSpace C α) :
    holderHeightSection C (W + V) = holderHeightSection C W + holderHeightSection C V := by
  apply holderHeightSection_eq_of_represents
  intro j q
  change (holderHeightSection C W (A.param (C.index j) q)).val +
      (holderHeightSection C V (A.param (C.index j) q)).val = (W.val j + V.val j) q
  rw [holderHeightSection_apply, holderHeightSection_apply]
  simp only [CkHolderSpaceOn.coe_add, Pi.add_apply]

private theorem holderHeightSection_smul (C : AnnularChartCover A)
    (a : ℝ) (W : linkNormalHolderHeightSpace C α) :
    holderHeightSection C (a • W) = a • holderHeightSection C W := by
  apply holderHeightSection_eq_of_represents
  intro j q
  change a • (holderHeightSection C W (A.param (C.index j) q)).val = (a • W.val j) q
  rw [holderHeightSection_apply]
  simp only [CkHolderSpaceOn.coe_smul, Pi.smul_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Uniform jets on a compact subchart are continuous linear observations of
the corresponding higher compatible Hölder height. -/
theorem exists_higherHolderChartJetCLM (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K)
    (hsource : K ⊆ (A.param i).source) :
    ∃ T : linkNormalChartHolderSpace C (2 + n) α →L[ℝ]
        (K →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec l) (Vec d)),
      ∀ W (p : K), T W p = iteratedFDeriv ℝ n (fun z =>
        (holderHeightSection C (linkHigherHolderHeightInclusionL C hα n W) (A.param i z)).val)
        p.val := by
  obtain ⟨B, hB, hjet⟩ := exists_chart_jet_bound_of_higherHolder C hα n i hK hsource
  let S := linkNormalChartHolderSpace C (2 + n) α
  let Y := ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec l) (Vec d)
  let f := higherHeightInChart C hα n i
  have hadd (W V : S) : f (W + V) = f W + f V := by
    funext p
    simp only [f, higherHeightInChart, map_add, holderHeightSection_add]
    rfl
  have hsmul (a : ℝ) (W : S) : f (a • W) = a • f W := by
    funext p
    simp only [f, higherHeightInChart, map_smul, holderHeightSection_smul]
    rfl
  have hcont (W : S) : Continuous fun p : K => iteratedFDeriv ℝ n (f W) p.val :=
    (show ContinuousOn (iteratedFDeriv ℝ n (f W)) K from fun p hp =>
      ((hjet W hp).1.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt).domRestrict
  let J (W : S) : K →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup _
    (hcont W) (B * ‖W‖) fun p => (hjet W p.property).2
  let L : S →ₗ[ℝ] (K →ᵇ Y) :=
    { toFun := J
      map_add' := fun W V => BoundedContinuousFunction.ext fun p => by
        change iteratedFDeriv ℝ n (f (W + V)) p.val =
          iteratedFDeriv ℝ n (f W) p.val + iteratedFDeriv ℝ n (f V) p.val
        rw [hadd, iteratedFDeriv_add_apply (hjet W p.property).1 (hjet V p.property).1]
      map_smul' := fun a W => BoundedContinuousFunction.ext fun p => by
        change iteratedFDeriv ℝ n (f (a • W)) p.val = a • iteratedFDeriv ℝ n (f W) p.val
        rw [hsmul, iteratedFDeriv_const_smul_apply (hjet W p.property).1] }
  have hb (W : S) : ‖L W‖ ≤ B * ‖W‖ := by
    change ‖J W‖ ≤ B * ‖W‖
    exact (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg W))).mpr
      fun (p : K) => (hjet W p.property).2
  let T : S →L[ℝ] (K →ᵇ Y) :=
    ⟨L, AddMonoidHomClass.continuous_of_bound L B hb⟩
  refine ⟨T, ?_⟩
  intro W p
  change iteratedFDeriv ℝ n (f W) p.val = _
  rfl

set_option maxHeartbeats 1600000 in
/-- Analyticity in all higher Hölder spaces over one finite chart cover gives
the uniform analytic jets of the normalized link chart on every compact subchart. -/
theorem analyticLinkJets_of_higherHolder (C : AnnularChartCover A)
    (hα : α ≤ 1) (chart : NormalizedLinkChart A k)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    (hheight : ∀ b : chart.domain, (chart.height b).val = holderHeightSection C (V b.val))
    (hHigher : ∀ n : ℕ, ∃ W : ↥(linkDegreeOneSubspace A k) → linkNormalChartHolderSpace C (2 + n) α,
      AnalyticOnNhd ℝ W chart.domain ∧ ∀ b ∈ chart.domain,
        linkHigherHolderHeightInclusionL C hα n (W b) = V b) :
    analyticLinkJets chart := by
  intro i c r _ hsource n
  obtain ⟨W, hW, hLower⟩ := hHigher n
  obtain ⟨T, hT⟩ := exists_higherHolderChartJetCLM C hα n i (isCompact_closedBall c r) hsource
  let S := linkNormalChartHolderSpace C (2 + n) α
  let Y := closedBall c r →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec l) (Vec d)
  have hTAt (w : S) : AnalyticAt ℝ (⇑T) w :=
    @ContinuousLinearMap.analyticAt ℝ _ ↥S _ _ Y _ _ T w
  refine ⟨fun b => T (W b), fun b hb => (hTAt (W b)).comp (f := W) (x := b) (hW b hb), ?_⟩
  intro b p
  rw [hT, hLower b.val b.property, hheight b]

end

end Schauder.Analyticity
