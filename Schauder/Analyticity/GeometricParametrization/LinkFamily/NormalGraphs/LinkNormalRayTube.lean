import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkNormalRayCoordinates

/-! # Uniform uniqueness of radial and normal coordinates near a compact link -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_mem_nhds_injOn_linkNormalRayPoint (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (θ : Γ) :
    ∃ U ∈ 𝓝 (linkNormalRayCenter θ), InjOn (linkNormalRayPoint (Γ := Γ)) U := by
  obtain ⟨i, hθ⟩ := A.covers θ
  let e := A.param i
  let p := e.symm θ
  have hp : p ∈ e.source := e.map_target hθ
  obtain ⟨δ, hδ, hinj⟩ := exists_ball_injOn_linkNormalRayChart A hs i p hp
  obtain ⟨V, hV, hpV, _, _, htransport⟩ := exists_unitAnnulusBaseNormalCoordinates A i p hs hp
  let U : Set (LinkNormalRayCoordinates Γ) := {z |
    dist z.val.1 1 < δ ∧ (z.val.2.1 ∈ e.target ∧ e.symm z.val.2.1 ∈ V ∩ ball p δ) ∧
      ‖z.val.2.2‖ < δ}
  have hθtarget : e.target ∈ 𝓝 θ := e.open_target.mem_nhds hθ
  have hθchart : ∀ᶠ a in 𝓝 θ, a ∈ e.target ∧ e.symm a ∈ V ∩ ball p δ :=
    Filter.Eventually.and hθtarget ((e.continuousOn_symm.continuousAt hθtarget).tendsto.eventually
      ((hV.inter isOpen_ball).mem_nhds ⟨hpV, mem_ball_self hδ⟩))
  let c := linkNormalRayCenter θ
  have hval : Continuous (Subtype.val : LinkNormalRayCoordinates Γ → ℝ × Γ × Vec d) :=
    continuous_subtype_val
  have hradial : ∀ᶠ z in 𝓝 c, dist z.val.1 1 < δ :=
    (hval.fst.continuousAt (x := c)).tendsto.eventually (ball_mem_nhds (1 : ℝ) hδ)
  have hangular : ∀ᶠ z : LinkNormalRayCoordinates Γ in 𝓝 c,
      z.val.2.1 ∈ e.target ∧ e.symm z.val.2.1 ∈ V ∩ ball p δ :=
    (hval.snd.fst.continuousAt (x := c)).tendsto.eventually hθchart
  have hnormal : ∀ᶠ z in 𝓝 c, ‖z.val.2.2‖ < δ := by
    simpa only [mem_ball, dist_zero_right] using
      (hval.snd.snd.continuousAt (x := c)).tendsto.eventually (ball_mem_nhds (0 : Vec d) hδ)
  refine ⟨U, hradial.and (hangular.and hnormal), ?_⟩
  let N := sphericalNormalFiber Γ (A.param i p)
  let X := ℝ × Vec l × N
  let decode (w : X) : ℝ × Γ × Vec d :=
    (w.1, e w.2.1, unitAnnulusBaseNormalCoordinates A i p w.2.1 w.2.2.val)
  have encode (z : LinkNormalRayCoordinates Γ) (hz : z ∈ U) :
      ∃ w ∈ ball (1, p, 0) δ, decode w = z.val := by
    let q := e.symm z.val.2.1
    have heq : e q = z.val.2.1 := e.right_inv hz.2.1.1
    have hzN : z.val.2.2 ∈ sphericalNormalFiber Γ (A.param i q) := by
      change z.val.2.2 ∈ sphericalNormalFiber Γ (e q)
      rw [heq]
      exact z.property
    obtain ⟨E, hE⟩ := htransport q hz.2.1.2.1
    let n : sphericalNormalFiber Γ (A.param i q) := ⟨z.val.2.2, hzN⟩
    let w : X := (z.val.1, q, E.symm n)
    refine ⟨w, ?_, Prod.ext rfl (Prod.ext heq ?_)⟩
    · change dist w (1, p, 0) < δ
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_zero_right]
      have hn : ‖E.symm n‖ < δ := by
        rw [E.symm.norm_map]
        exact hz.2.2
      exact ⟨hz.1, hz.2.1.2.2, hn⟩
    · change unitAnnulusBaseNormalCoordinates A i p q (E.symm n).val = z.val.2.2
      rw [← hE, E.apply_symm_apply]
  intro z hz z' hz' heq
  obtain ⟨w, hw, hdecode⟩ := encode z hz
  obtain ⟨w', hw', hdecode'⟩ := encode z' hz'
  let point (v : ℝ × Γ × Vec d) : Vec d := v.1 • v.2.1.val - v.2.2
  have hwEq : point (decode w) = point (decode w') :=
    (congrArg point hdecode).trans (heq.trans (congrArg point hdecode').symm)
  have hww' : w = w' := hinj hw hw' hwEq
  exact Subtype.ext (hdecode.symm.trans ((congrArg decode hww').trans hdecode'))

/-- The radial and normal coordinates are unique on a uniform metric thickening
of the reference link in the space of normal rays. -/
theorem exists_thickening_injOn_linkNormalRayPoint (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (linkNormalRayPoint (Γ := Γ))
      (thickening δ (range (linkNormalRayCenter (Γ := Γ)))) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hcenter : Continuous (linkNormalRayCenter (Γ := Γ)) :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).subtype_mk _
  have hcompact : IsCompact (range (linkNormalRayCenter (Γ := Γ))) := isCompact_range hcenter
  have hcenterInj : InjOn (linkNormalRayPoint (Γ := Γ)) (range (linkNormalRayCenter (Γ := Γ))) := by
    rintro _ ⟨θ, rfl⟩ _ ⟨θ', rfl⟩ heq
    have hθ : θ.val = θ'.val := by
      simpa only [linkNormalRayPoint, linkNormalRayCenter, one_smul, sub_zero] using heq
    exact congrArg linkNormalRayCenter (Subtype.ext hθ)
  have hval : Continuous (Subtype.val : LinkNormalRayCoordinates Γ → ℝ × Γ × Vec d) :=
    continuous_subtype_val
  have hpoint : Continuous (linkNormalRayPoint (Γ := Γ)) :=
    (hval.fst.smul (continuous_subtype_val.comp hval.snd.fst)).sub hval.snd.snd
  obtain ⟨U, hU, hcover, hinj⟩ := hcenterInj.exists_isOpen_superset hcompact
    (fun _ _ ↦ hpoint.continuousAt) (by
      rintro _ ⟨θ, rfl⟩
      exact exists_mem_nhds_injOn_linkNormalRayPoint A hs θ)
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_thickening_subset_open hU hcover
  exact ⟨δ, hδ, hinj.mono hthick⟩

end

end Schauder.Analyticity
