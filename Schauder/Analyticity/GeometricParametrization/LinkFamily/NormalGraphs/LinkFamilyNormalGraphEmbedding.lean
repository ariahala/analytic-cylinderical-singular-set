import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-!
# Embedding of a small spherical normal graph

Along a fixed smooth normal section, the spherical normal graph map is an
embedding for time sufficiently close to zero.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem continuous_linkDirection_smul (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    Continuous (fun z : ℝ × Γ => linkDirection (z.1 • u.val) z.2) := by
  let _ := A.chartedSpace
  let B (z : ℝ × Γ) : Vec d := z.2.val + z.1 • (u.val z.2).val
  have hu : Continuous (fun θ : Γ => (u.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hθ : Continuous (fun z : ℝ × Γ => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hB : Continuous B := hθ.add (continuous_fst.smul (hu.comp continuous_snd))
  have hn (z : ℝ × Γ) : ‖B z‖ ≠ 0 := by
    intro hz
    have h := linkDirection_mem_sphere (z.1 • u.val) z.2 (hsphere z.2)
    rw [Metric.mem_sphere, dist_zero_right] at h
    change ‖(‖B z‖⁻¹ : ℝ) • B z‖ = 1 at h
    simp [hz] at h
  exact (hB.norm.inv₀ hn).smul hB

set_option maxHeartbeats 600000 in
private theorem exists_nhds_injOn_augmentedLinkNormalGraphChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
    ∃ s ∈ 𝓝 ((0 : ℝ), p), Set.InjOn (fun z : ℝ × Vec l =>
      (z.1, (linkNormalGraphChart A (z.1 • u.val) i z.2).val)) s := by
  let F (z : ℝ × Vec l) := (linkNormalGraphChart A (z.1 • u.val) i z.2).val
  let G (z : ℝ × Vec l) := (z.1, F z)
  let D := fderiv ℝ F ((0 : ℝ), p)
  let J := ContinuousLinearMap.inr ℝ ℝ (Vec l)
  let L := (ContinuousLinearMap.fst ℝ ℝ (Vec l)).prod D
  have hF : ContDiffAt ℝ 1 F ((0 : ℝ), p) :=
    contDiffAt_linkNormalGraphChart_variation A hsphere u i hp 1
  have hG : ContDiffAt ℝ 1 G ((0 : ℝ), p) := contDiffAt_fst.prodMk hF
  have hD : HasFDerivAt F D ((0 : ℝ), p) := (hF.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt G L ((0 : ℝ), p) := hasFDerivAt_fst.prodMk hD
  have hslice : fderiv ℝ (fun q => F (0, q)) p = D.comp J :=
    (hD.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p)).fderiv
  have hbase : (fun q : Vec l => F (0, q)) = fun q => ((A.param i) q).val := by
    funext q
    change linkDirection (0 • u.val) (A.param i q) = (A.param i q).val
    rw [zero_smul]
    simp [linkDirection, hsphere (A.param i q)]
  have hsliceInj : Function.Injective (D.comp J) := by
    rw [← hslice, hbase]
    exact A.regular_param i p hp
  have hLinj : Function.Injective L := by
    rintro ⟨t, q⟩ ⟨s, r⟩ h
    have hts : t = s := congrArg Prod.fst h
    subst s
    have hqr : D (t, q) = D (t, r) := congrArg Prod.snd h
    have hdiff : D ((t, q) - (t, 0)) = D ((t, r) - (t, 0)) := by
      rw [map_sub, map_sub, hqr]
    have hr : D (0, q) = D (0, r) := by
      simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using hdiff
    exact Prod.ext rfl (hsliceInj hr)
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hLinj
  have hRL : R.comp L = ContinuousLinearMap.id ℝ (ℝ × Vec l) := ContinuousLinearMap.ext hR
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × Vec l)
  have hstrict : HasStrictFDerivAt (fun z => R (G z))
      (I : (ℝ × Vec l) →L[ℝ] (ℝ × Vec l)) ((0 : ℝ), p) := by
    change HasStrictFDerivAt (fun z => R (G z)) (ContinuousLinearMap.id ℝ _) ((0 : ℝ), p)
    rw [← hRL]
    have hR' : HasStrictFDerivAt R R (G (0, p)) := R.hasStrictFDerivAt
    exact hR'.comp (0, p) (hG.hasStrictFDerivAt hL (by simp))
  let e := hstrict.toOpenPartialHomeomorph (fun z => R (G z))
  have he : ((0 : ℝ), p) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source, e.open_source.mem_nhds he, ?_⟩
  intro a ha b hb hab
  apply e.injOn ha hb
  change R (G a) = R (G b)
  exact congrArg (fun y => R y) hab

set_option maxHeartbeats 900000 in
private theorem eventually_linkDirection_eq_imp_eq_diag (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) (θ : Γ) :
    ∀ᶠ z : ℝ × (Γ × Γ) in 𝓝 (0, (θ, θ)),
      linkDirection (z.1 • u.val) z.2.1 = linkDirection (z.1 • u.val) z.2.2 → z.2.1 = z.2.2 := by
  obtain ⟨i, hθ⟩ := A.covers θ
  let x := A.param i
  let p := x.symm θ
  have hp : p ∈ x.source := x.map_target hθ
  obtain ⟨s, hs, hsinj⟩ := exists_nhds_injOn_augmentedLinkNormalGraphChart A hsphere u i hp
  have hpull (π : Γ × Γ → Γ) (hπ : Continuous π) (hπθ : π (θ, θ) = θ) :
      ∀ᶠ z : ℝ × (Γ × Γ) in 𝓝 (0, (θ, θ)),
        π z.2 ∈ x.target ∧ (z.1, x.symm (π z.2)) ∈ s := by
    let c (z : ℝ × (Γ × Γ)) := π z.2
    have hcoord : ContinuousAt c ((0 : ℝ), (θ, θ)) := (hπ.comp continuous_snd).continuousAt
    have hxinv : ContinuousAt x.symm (c (0, (θ, θ))) := by
      change ContinuousAt x.symm (π (θ, θ))
      rw [hπθ]
      exact x.continuousAt_symm hθ
    have hcomp : ContinuousAt (x.symm ∘ c) ((0 : ℝ), (θ, θ)) := hxinv.comp hcoord
    have hfirst : ContinuousAt (Prod.fst : ℝ × (Γ × Γ) → ℝ) ((0 : ℝ), (θ, θ)) := continuousAt_fst
    have hpair := hfirst.prodMk hcomp
    have htarget : x.target ∈ 𝓝 (c (0, (θ, θ))) := by
      change x.target ∈ 𝓝 (π (θ, θ))
      rw [hπθ]
      exact x.open_target.mem_nhds hθ
    have hs' : s ∈ 𝓝 ((0 : ℝ), x.symm (π (θ, θ))) := by simpa only [hπθ] using hs
    exact (hcoord.eventually_mem htarget).and (hpair.eventually_mem hs')
  filter_upwards [hpull Prod.fst continuous_fst rfl, hpull Prod.snd continuous_snd rfl] with z h1 h2
  intro hz
  have haug : (z.1, (linkNormalGraphChart A (z.1 • u.val) i (x.symm z.2.1)).val) =
      (z.1, (linkNormalGraphChart A (z.1 • u.val) i (x.symm z.2.2)).val) := by
    change (z.1, linkDirection (z.1 • u.val) (x (x.symm z.2.1))) =
      (z.1, linkDirection (z.1 • u.val) (x (x.symm z.2.2)))
    rw [x.right_inv h1.1, x.right_inv h2.1, hz]
  have hparams : x.symm z.2.1 = x.symm z.2.2 := congrArg Prod.snd (hsinj h1.2 h2.2 haug)
  calc
    z.2.1 = x (x.symm z.2.1) := (x.right_inv h1.1).symm
    _ = x (x.symm z.2.2) := congrArg (fun q => x q) hparams
    _ = z.2.2 := x.right_inv h2.1

private theorem eventually_ne_pair_of_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {G : ℝ × X → Y} (hG : Continuous G) {θ η : X} (hne : G (0, θ) ≠ G (0, η)) :
    ∀ᶠ z : ℝ × (X × X) in 𝓝 (0, (θ, η)), G (z.1, z.2.1) ≠ G (z.1, z.2.2) := by
  let left (z : ℝ × (X × X)) := (z.1, z.2.1)
  let right (z : ℝ × (X × X)) := (z.1, z.2.2)
  have hleft : Continuous left := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hright : Continuous right := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hl : ContinuousAt (G ∘ left) ((0 : ℝ), (θ, η)) := (hG.comp hleft).continuousAt
  have hr : ContinuousAt (G ∘ right) ((0 : ℝ), (θ, η)) := (hG.comp hright).continuousAt
  exact (hl.ne_iff_eventually_ne hr).mp hne

set_option maxHeartbeats 900000 in
/-- Along a fixed smooth normal line, the spherical graph embeds the compact
link for all sufficiently small parameters. -/
theorem eventually_isEmbedding_linkDirection_smul_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    ∀ᶠ t : ℝ in 𝓝 0, Topology.IsEmbedding (linkDirection (t • u.val)) := by
  let G (z : ℝ × Γ) := linkDirection (z.1 • u.val) z.2
  have hG : Continuous G := continuous_linkDirection_smul A hsphere u
  have hzero (θ : Γ) : G (0, θ) = θ.val := by simp [G, linkDirection, hsphere θ]
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hpairs : ∀ v ∈ (Set.univ : Set (Γ × Γ)),
      ∀ᶠ z : ℝ × (Γ × Γ) in 𝓝 (0, v), G (z.1, z.2.1) = G (z.1, z.2.2) → z.2.1 = z.2.2 := by
    rintro ⟨θ, η⟩ _
    by_cases hθη : θ = η
    · subst η
      exact eventually_linkDirection_eq_imp_eq_diag A hsphere u θ
    · have hne : G (0, θ) ≠ G (0, η) := by
        rw [hzero, hzero]
        exact fun h => hθη (Subtype.ext h)
      exact (eventually_ne_pair_of_ne hG hne).mono fun _ hz h => (hz h).elim
  have hcompact : IsCompact (Set.univ : Set (Γ × Γ)) := isCompact_univ
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ (Set.univ : Set (Γ × Γ)),
      G (t, v.1) = G (t, v.2) → v.1 = v.2 :=
    hcompact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t v => G (t, v.1) = G (t, v.2) → v.1 = v.2) hpairs
  filter_upwards [hnear] with t ht
  let slice (θ : Γ) := (t, θ)
  have hs : Continuous slice := continuous_const.prodMk continuous_id
  have hcont : Continuous (G ∘ slice) := hG.comp hs
  have hinj : Function.Injective (G ∘ slice) := fun θ η h => ht (θ, η) (Set.mem_univ _) h
  exact (hcont.isClosedEmbedding hinj).isEmbedding

end Schauder.Analyticity
