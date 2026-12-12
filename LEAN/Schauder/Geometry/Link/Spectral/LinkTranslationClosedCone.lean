import Schauder.Geometry.Link.Charts.LinkCone
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Translation along a common tangent direction of a radial cone -/

namespace Schauder

open Set Filter Metric
open scoped Topology ContDiff

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- Away from the origin the radial cone is the preimage of the link under normalization. -/
theorem mem_radialCone_iff_normalize_mem (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {x : Vec d} (hx : x ≠ 0) : x ∈ radialCone Γ ↔ NormedSpace.normalize x ∈ Γ := by
  constructor
  · rintro (h | ⟨r,θ,hr,rfl⟩)
    · exact (hx h).elim
    · simpa only [NormedSpace.normalize_smul_of_pos hr,
        NormedSpace.normalize_eq_self_of_norm_eq_one (hsphere θ)] using θ.property
  · intro h
    exact Or.inr ⟨‖x‖, ⟨_,h⟩, norm_pos_iff.mpr hx, (NormedSpace.norm_smul_normalize x).symm⟩

/-- The cone over a compact spherical link includes all its limit points. -/
theorem isClosed_radialCone_of_compact (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    IsClosed (radialCone Γ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : x ≠ 0 := fun he => hx (he ▸ (show (0 : Vec d) ∈ radialCone Γ from Or.inl rfl))
  have hn : ContinuousAt (NormedSpace.normalize : Vec d → Vec d) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx')).smul continuousAt_id
  have hm : NormedSpace.normalize x ∈ Γᶜ := fun h => hx ((mem_radialCone_iff_normalize_mem hsphere hx').2 h)
  filter_upwards [isOpen_ne.mem_nhds hx', hn.preimage_mem_nhds (hΓ.isClosed.isOpen_compl.mem_nhds hm)] with y hy hn'
  exact fun h => hn' ((mem_radialCone_iff_normalize_mem hsphere hy).1 h)

/-- Positive homotheties about the vertex preserve the radial cone. -/
theorem pos_smul_mem_radialCone {x : Vec d} (hx : x ∈ radialCone Γ) {t : ℝ} (ht : 0 < t) :
    t • x ∈ radialCone Γ := by
  rcases hx with he | ⟨r,θ,hr,rfl⟩
  · rw [he, smul_zero]
    exact Or.inl rfl
  · exact Or.inr ⟨t*r,θ,mul_pos ht hr,(mul_smul t r θ.val).symm⟩

/-- Local translation of the regular points continues along a whole affine line
provided that line misses the vertex. -/
theorem line_mem_of_local_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsClosed S) {c x : E} (hx : x ∈ S)
    (havoid : ∀ t : ℝ, x + t • c ≠ 0)
    (hlocal : ∀ y ∈ S, y ≠ 0 → ∀ᶠ t : ℝ in 𝓝 0, y + t • c ∈ S) :
    ∀ t : ℝ, x + t • c ∈ S := by
  let f (t : ℝ) := x + t • c
  have hclosed : IsClosed (f ⁻¹' S) := hS.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hopen : IsOpen (f ⁻¹' S) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hnear : Tendsto (fun u : ℝ => u-t) (𝓝 t) (𝓝 0) := by
      simpa only [id_eq, sub_self] using ((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 t) (𝓝 t)).sub (tendsto_const_nhds (x := t)))
    filter_upwards [hnear.eventually (hlocal (f t) ht (havoid t))] with u hu
    change x + t • c + (u-t) • c ∈ S at hu
    change x + u • c ∈ S
    rwa [add_assoc, ← add_smul, add_sub_cancel] at hu
  have hne : (f ⁻¹' S).Nonempty := ⟨0, by simpa [f] using hx⟩
  have hu := (show IsClopen (f ⁻¹' S) from ⟨hclosed,hopen⟩).eq_univ hne
  exact fun t => (show t ∈ f ⁻¹' S from hu ▸ mem_univ t)

/-- A single parallel line disjoint from the vertex forces the whole axis into
a closed radial cone, by dilating that line to the vertex. -/
theorem smul_mem_radialCone_of_parallel_line (hclosed : IsClosed (radialCone Γ)) {x c : Vec d}
    (hline : ∀ t : ℝ, x + t • c ∈ radialCone Γ) (a : ℝ) : a • c ∈ radialCone Γ := by
  have hlim : Tendsto (fun t : ℝ => t • x + a • c) (𝓝[>] 0) (𝓝 (a • c)) := by
    have h : ContinuousAt (fun t : ℝ => t • x + a • c) 0 :=
      (continuousAt_id.smul continuousAt_const).add continuousAt_const
    simpa only [zero_smul,zero_add] using (h.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t • x + a • c) (𝓝[>] 0) (𝓝 ((0:ℝ) • x + a • c)))
  apply hclosed.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h := pos_smul_mem_radialCone (hline (a/t)) ht'
  rwa [smul_add, smul_smul, show t * (a/t) = a by field_simp] at h

/-- Local straight-line flow and one angular point outside the axis imply translation
invariance of the entire closed cone, including the line through its vertex. -/
theorem radialCone_translation_of_local (hclosed : IsClosed (radialCone Γ)) {c : Vec d}
    (hoff : ∃ x ∈ radialCone Γ, ∀ t : ℝ, x + t • c ≠ 0)
    (hlocal : ∀ x ∈ radialCone Γ, x ≠ 0 → ∀ᶠ t : ℝ in 𝓝 0, x + t • c ∈ radialCone Γ) :
    ∀ x ∈ radialCone Γ, ∀ t : ℝ, x + t • c ∈ radialCone Γ := by
  obtain ⟨q,hq,havoid⟩ := hoff
  have haxis := smul_mem_radialCone_of_parallel_line hclosed (line_mem_of_local_translation hclosed hq havoid hlocal)
  intro x hx
  by_cases ha : ∀ t : ℝ, x + t • c ≠ 0
  · exact line_mem_of_local_translation hclosed hx ha hlocal
  · push Not at ha
    obtain ⟨b,hb⟩ := ha
    have he : x = -(b • c) := eq_neg_of_add_eq_zero_left hb
    intro t
    rw [he, ← neg_smul, ← add_smul]
    exact haxis _

/-- Translating an embedded smooth chart along a symmetry of its carrier preserves
regularity at the translated point. -/
theorem is_smooth_embedded_point_translate {S : Set (Vec d)} {c : Vec d}
    (hadd : ∀ x ∈ S, x + c ∈ S) (hsub : ∀ x ∈ S, x - c ∈ S)
    (x : S) (hx : is_smooth_embedded_point l x) :
    is_smooth_embedded_point l (⟨x.val+c,hadd _ x.property⟩ : S) := by
  let h : S ≃ₜ S := {
    toFun := fun x => ⟨x.val+c,hadd _ x.property⟩
    invFun := fun x => ⟨x.val-c,hsub _ x.property⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val c)
    right_inv := fun x => Subtype.ext (sub_add_cancel x.val c)
    continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
    continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _ }
  obtain ⟨e,he,hS,hD⟩ := hx
  refine ⟨e.transHomeomorph h, ?_,fun k => (hS k).add contDiffOn_const,?_⟩
  · change h.symm (h x) ∈ e.target
    simpa using he
  · intro p hp
    have hdiff := ((hS 1).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (fun q => (e q).val + c) p)
    rw [(hdiff.hasFDerivAt.add_const c).fderiv]
    exact hD p hp

/-- A cone whose singular set consists of its vertex has no nonzero global
translation direction. -/
theorem eq_zero_of_isolatedVertex_translation (hvertex : has_isolated_cone_vertex l Γ)
    {c : Vec d} (htrans : ∀ x ∈ radialCone Γ, ∀ t : ℝ, x+t•c ∈ radialCone Γ) : c=0 := by
  by_contra hc
  have hadd (x : Vec d) (hx : x ∈ radialCone Γ) : x + (-c) ∈ radialCone Γ := by
    simpa using htrans x hx (-1)
  have hsub (x : Vec d) (hx : x ∈ radialCone Γ) : x - (-c) ∈ radialCone Γ := by
    simpa using htrans x hx 1
  have hcS : c ∈ radialCone Γ := by simpa using htrans 0 (Or.inl rfl) 1
  have hs := is_smooth_embedded_point_translate hadd hsub (⟨c,hcS⟩ : radialCone Γ) (hvertex.1 _ hc)
  apply hvertex.2
  convert hs using 1
  simp

end Schauder
