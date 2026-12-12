import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-! Gluing smooth local representatives of an order-zero angular Sobolev jet. -/

namespace Schauder

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_ae_subsequence_of_Lp_limit {μ : Measure (Vec l)}
    {v : ℕ → Lp (Vec d) 2 μ} {u : Lp (Vec d) 2 μ}
    {g : ℕ → Vec l → Vec d} {f : Vec l → Vec d}
    (h : Tendsto v atTop (𝓝 u)) (hg : ∀ j, v j =ᵐ[μ] g j) (hf : u =ᵐ[μ] f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ p ∂μ, Tendsto (fun j => g (σ j) p) atTop (𝓝 (f p)) := by
  obtain ⟨σ, hσ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr hg, hf] with p hlim hp hp'
  rw [← hp']
  exact Tendsto.congr (fun j => hp (σ j)) hlim

private theorem isOpen_linkChart_overlap (A : LinkAtlas l Γ) {i j : Fin A.count}
    {S T : Set (Vec l)} (hS : IsOpen S) (hT : IsOpen T)
    (hSi : S ⊆ (A.param i).source) (hTj : T ⊆ (A.param j).source) :
    IsOpen (S ∩ (A.param i) ⁻¹' ((A.param j) '' T)) :=
  ((A.param i).continuousOn.mono hSi).isOpen_inter_preimage hS
    ((A.param j).isOpen_image_of_subset_source hT hTj)

private theorem ae_restrict_linkChart_transition (A : LinkAtlas l Γ) {i j : Fin A.count}
    {S T : Set (Vec l)} (hS : IsOpen S) (hT : IsOpen T)
    (hSi : S ⊆ (A.param i).source) (hTj : T ⊆ (A.param j).source)
    {P : Vec l → Prop}
    (hP : ∀ᵐ q ∂(volume : Measure (Vec l)).restrict T, P q) :
    ∀ᵐ p ∂(volume : Measure (Vec l)).restrict (S ∩ (A.param i) ⁻¹' ((A.param j) '' T)),
      P ((A.param j).symm ((A.param i) p)) := by
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let y := A.param j
  let E : Set (Vec l) := {q | q ∈ T ∧ ¬P q ∧ y q ∈ x.target}
  let F (q : Vec l) := x.symm (y q)
  have hbad : μ {q | ¬(q ∈ T → P q)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' hT.measurableSet).mp hP)
  have hsub : E ⊆ {q | ¬(q ∈ T → P q)} := fun _ hq h => hq.2.1 (h hq.1)
  have hE : μ E = 0 := measure_mono_null hsub hbad
  have hF : DifferentiableOn ℝ F E := by
    intro q hq
    exact ((A.contDiffAt_transition (hTj hq.1) hq.2.2 1).differentiableAt
      (by decide)).differentiableWithinAt
  have hnull : μ (F '' E) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hF hE
  have hae : ∀ᵐ p ∂μ, p ∉ F '' E := measure_eq_zero_iff_ae_notMem.mp hnull
  apply (ae_restrict_iff' (isOpen_linkChart_overlap A hS hT hSi hTj).measurableSet).mpr
  filter_upwards [hae] with p hp hmem
  obtain ⟨q, hq, hval⟩ := hmem.2
  have heq : y.symm (x p) = q := by
    rw [← hval, y.left_inv (hTj hq)]
  change P (y.symm (x p))
  rw [heq]
  by_contra hn
  apply hp
  refine ⟨q, ⟨hq, hn, ?_⟩, ?_⟩
  · rw [hval]
    exact x.map_source (hSi hmem.1)
  · change x.symm (y q) = p
    rw [hval, x.left_inv (hSi hmem.1)]

/-- A completed order-zero jet with smooth local representatives in chart
coordinates is represented by a single global smooth normal section. -/
theorem LinkAtlas.exists_smoothNormalSection_of_locally_smoothLinkSobolev_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : LinkSobolev A 0)
    (hloc : ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
      ∃ Ω : Opens (Vec l), p ∈ Ω ∧ (Ω : Set (Vec l)) ⊆ (A.param i).source ∧
      ∃ P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω),
        (∀ W : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 W)
          =ᵐ[(volume : Measure (Vec l)).restrict Ω] (fun q => (W.val (A.param i q)).val)) ∧
        ∃ f : Vec l → Vec d, ContDiffOn ℝ ∞ f Ω ∧
          P u =ᵐ[(volume : Measure (Vec l)).restrict Ω] f) :
    ∃ W : SmoothNormalSection A, smoothLinkSobolev A hsphere 0 W = u := by
  classical
  let μ : Measure (Vec l) := volume
  let X := (i : Fin A.count) × (A.param i).source
  have hloc' (a : X) := hloc a.1 a.2.val a.2.property
  choose Ω ha hΩ P hP f hf hfu using hloc'
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_smoothLinkSobolev A hsphere 0 u)
  choose U hU using hv
  have hlim : Tendsto (fun j => smoothLinkSobolev A hsphere 0 (U j)) atTop (𝓝 u) := by
    simpa only [hU] using hvlim
  have hlocalSeq (a : X) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ p ∂μ.restrict (Ω a),
        Tendsto (fun k => ((U (σ (τ k))).val (A.param a.1 p)).val) atTop (𝓝 (f a p)) :=
    exists_ae_subsequence_of_Lp_limit
      ((P a).continuous.continuousAt.tendsto.comp (hlim.comp hσ))
      (fun k => hP a (U (σ k))) (hfu a)
  have hnormal (a : X) (p : Vec l) (hp : p ∈ Ω a) :
      f a p ∈ sphericalNormalFiber Γ (A.param a.1 p) := by
    let L (p : Vec l) := (sphericalNormalFiber Γ (A.param a.1 p)).starProjection
    obtain ⟨σ, _, hσ⟩ := hlocalSeq a tendsto_id
    have hae : (fun p => L p (f a p)) =ᵐ[μ.restrict (Ω a)] f a := by
      filter_upwards [hσ] with p hconv
      apply Submodule.starProjection_eq_self_iff.mpr
      have hclosed : IsClosed (sphericalNormalFiber Γ (A.param a.1 p) : Set (Vec d)) :=
        (sphericalNormalFiber Γ (A.param a.1 p)).isClosed_of_finiteDimensional
      exact hclosed.mem_of_tendsto hconv
        (Filter.Eventually.of_forall fun k => ((U (σ k)).val (A.param a.1 p)).property)
    have hL : ContinuousOn L (Ω a) := by
      intro q hq
      have h := A.contDiffAt_sphericalNormalProjection hsphere (hΩ a hq) 0
      exact h.continuousAt.continuousWithinAt
    exact Submodule.starProjection_eq_self_iff.mp
      (Measure.eqOn_open_of_ae_eq hae (Ω a).isOpen (hL.clm_apply (hf a).continuousOn)
        (hf a).continuousOn hp)
  have hoverlap (a b : X) (p : Vec l) (hp : p ∈ Ω a)
      (hpb : (A.param a.1) p ∈ (A.param b.1) '' (Ω b : Set (Vec l))) :
      f a p = f b ((A.param b.1).symm ((A.param a.1) p)) := by
    let x := A.param a.1
    let y := A.param b.1
    let O := (Ω a : Set (Vec l)) ∩ x ⁻¹' (y '' (Ω b : Set (Vec l)))
    let T (q : Vec l) := y.symm (x q)
    have hOpen : IsOpen O := isOpen_linkChart_overlap A (Ω a).isOpen (Ω b).isOpen (hΩ a) (hΩ b)
    have htarget (q : Vec l) (hq : q ∈ O) : x q ∈ y.target := by
      obtain ⟨r, hr, hval⟩ := hq.2
      rw [← hval]
      exact y.map_source (hΩ b hr)
    have hmaps : MapsTo T O (Ω b) := by
      intro q hq
      obtain ⟨r, hr, hval⟩ := hq.2
      change y.symm (x q) ∈ Ω b
      rw [← hval, y.left_inv (hΩ b hr)]
      exact hr
    obtain ⟨σ, hσ, hσa⟩ := hlocalSeq a tendsto_id
    obtain ⟨τ, hτ, hτb⟩ := hlocalSeq b hσ.tendsto_atTop
    have hτa := ae_restrict_of_ae_restrict_of_subset (show O ⊆ (Ω a : Set (Vec l)) from inter_subset_left)
      (hσa.mono fun q hq => hq.comp hτ.tendsto_atTop)
    have hτb' := ae_restrict_linkChart_transition A (Ω a).isOpen (Ω b).isOpen (hΩ a) (hΩ b) hτb
    have hae : f a =ᵐ[μ.restrict O] f b ∘ T := by
      filter_upwards [hτa, hτb', ae_restrict_mem hOpen.measurableSet] with q hqa hqb hq
      change Tendsto (fun k => ((U (σ (τ k))).val (y (T q))).val) atTop (𝓝 (f b (T q))) at hqb
      rw [show y (T q) = x q from y.right_inv (htarget q hq)] at hqb
      exact tendsto_nhds_unique hqa hqb
    have hT : ContinuousOn T O := by
      intro q hq
      exact ((A.contDiffAt_transition (hΩ a hq.1) (htarget q hq) 0).continuousAt).continuousWithinAt
    exact Measure.eqOn_open_of_ae_eq hae hOpen ((hf a).continuousOn.mono inter_subset_left)
      ((hf b).continuousOn.comp hT hmaps) ⟨hp, hpb⟩
  choose i hi using A.covers
  let a (θ : Γ) : X :=
    ⟨i θ, ⟨(A.param (i θ)).symm θ, (A.param (i θ)).map_target (hi θ)⟩⟩
  have ha' (θ : Γ) : (A.param (a θ).1) (a θ).2.val = θ :=
    (A.param (i θ)).right_inv (hi θ)
  let W₀ : NormalSection Γ := fun θ =>
    ⟨f (a θ) (a θ).2.val, by
      have h := hnormal (a θ) (a θ).2.val (ha (a θ))
      rw [ha' θ] at h
      exact h⟩
  have hW₀ (b : X) (p : Vec l) (hp : p ∈ Ω b) :
      (W₀ (A.param b.1 p)).val = f b p := by
    let θ := A.param b.1 p
    have hθ : θ ∈ (A.param (a θ).1) '' (Ω (a θ) : Set (Vec l)) :=
      ⟨(a θ).2.val, ha (a θ), ha' θ⟩
    exact (hoverlap b (a θ) p hp hθ).symm
  let W : SmoothNormalSection A := ⟨W₀, by
    intro j m p hp
    let b : X := ⟨j, ⟨p, hp⟩⟩
    have hb : p ∈ Ω b := ha b
    have hd := (contDiffOn_infty.mp (hf b) m).contDiffAt ((Ω b).isOpen.mem_nhds hb)
    refine (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(Ω b).isOpen.mem_nhds hb] with q hq
    exact hW₀ b q hq⟩
  refine ⟨W, Subtype.ext (smoothLinkSobolev_eq_of_ae A hsphere W ?_)⟩
  rintro ⟨e, j, I⟩
  have he : e = 0 := Fin.eq_zero e
  subst e
  let t : LinkJetIndex A 0 := ⟨0, j, I⟩
  let K : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : LinkJetIndex A 0 => Lp (Vec d) 2 μ) t).comp
      (linkSobolevSubspace A 0).subtypeL
  have hweight (V : SmoothNormalSection A) (p : Vec l) :
      weightedJetComponent A V t p = (A.integrationCell j).indicator
        (fun q => Real.sqrt (Real.sqrt (linkChartMetric (A.param j) q).det) •
          (V.val (A.param j q)).val) p := by
    simp [weightedJetComponent, t, linkFrameJet, linkChartJet]
  obtain ⟨σ, hσ, hσK⟩ := exists_ae_subsequence_of_Lp_limit
    (v := fun k => K (smoothLinkSobolev A hsphere 0 (U k))) (u := K u)
    ((K.continuous.continuousAt.tendsto).comp hlim)
    (fun k => ae_smoothLinkSobolev A hsphere (U k) t) (Filter.EventuallyEq.rfl)
  have hPatch (x : (A.param j).source) :
      ∀ᵐ p ∂μ.restrict (Ω (⟨j, x⟩ : X)), (u.val t) p = weightedJetComponent A W t p := by
    let b : X := ⟨j, x⟩
    obtain ⟨τ, hτ, hτP⟩ := hlocalSeq b hσ.tendsto_atTop
    have hτK := ae_restrict_of_ae (s := (Ω b : Set (Vec l)))
      (hσK.mono fun p hp => hp.comp hτ.tendsto_atTop)
    filter_upwards [hτK, hτP, ae_restrict_mem (Ω b).isOpen.measurableSet] with p h₁ h₂ hp
    change Tendsto (fun k => weightedJetComponent A (U (σ (τ k))) t p) atTop
      (𝓝 ((u.val t) p)) at h₁
    change Tendsto (fun k => ((U (σ (τ k))).val (A.param j p)).val) atTop (𝓝 (f b p)) at h₂
    by_cases hc : p ∈ A.integrationCell j
    · simp only [hweight, indicator_of_mem hc] at h₁ ⊢
      have hW : (W.val (A.param j p)).val = f b p := hW₀ b p hp
      rw [hW]
      exact tendsto_nhds_unique h₁ (h₂.const_smul _)
    · simp only [hweight, indicator_of_notMem hc] at h₁ ⊢
      exact tendsto_nhds_unique h₁ tendsto_const_nhds
  let V (x : (A.param j).source) : Set (Vec l) := Ω (⟨j, x⟩ : X)
  have hcov : (A.param j).source ⊆ ⋃ x, V x := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, ha (⟨j, ⟨p, hp⟩⟩ : X)⟩
  have hL : IsLindelof (A.param j).source := HereditarilyLindelofSpace.isLindelof _
  obtain ⟨D, hD, hDcov⟩ := hL.elim_countable_subcover V
    (fun x => (Ω (⟨j, x⟩ : X)).isOpen) hcov
  have hset : (A.param j).source = ⋃ x ∈ D, V x :=
    subset_antisymm hDcov (iUnion₂_subset fun x _ => hΩ (⟨j, x⟩ : X))
  have hon : ∀ᵐ p ∂μ.restrict (A.param j).source, (u.val t) p = weightedJetComponent A W t p := by
    rw [hset, ae_restrict_biUnion_eq V hD]
    simp only [Filter.eventually_iSup]
    exact fun x _ => hPatch x
  have hon' := (ae_restrict_iff' (A.param j).open_source.measurableSet).mp hon
  filter_upwards [hon', ae_eq_zero_off_integrationCell_linkSobolev A u t] with p h₁ h₂
  by_cases hp : p ∈ (A.param j).source
  · exact h₁ hp
  · have hc : p ∉ A.integrationCell j := fun h => hp h.1
    rw [h₂ hc, hweight, indicator_of_notMem hc]

end Schauder
