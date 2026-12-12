import Schauder.Geometry.Link.Charts.LinkCone
import Mathlib.Analysis.Normed.Module.Normalize

/-! # A positive-dimensional spherical link has points off every axis -/

namespace Schauder

open Set Filter
open scoped Topology ContDiff

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- Every nonempty regular angular chart of positive dimension has infinitely many
image points. -/
theorem LinkAtlas.infinite_of_pos (A : LinkAtlas l Γ) (hl : 0 < l) (hne : Γ.Nonempty) :
    Γ.Infinite := by
  intro hfin
  classical
  let _ : NeZero l := ⟨hl.ne'⟩
  let _ : Fintype Γ := hfin.fintype
  obtain ⟨x,hx⟩ := hne
  let θ : Γ := ⟨x,hx⟩
  obtain ⟨i,hi⟩ := A.covers θ
  let e := A.param i
  let p := e.symm θ
  have hp : p ∈ e.source := e.map_target hi
  have hopen : IsOpen ({e p} : Set Γ) := isOpen_discrete _
  have hnear := e.continuousAt hp |>.preimage_mem_nhds (hopen.mem_nhds (mem_singleton (e p)))
  have heq : (fun q : Vec l => (e q).val) =ᶠ[𝓝 p] (fun _ => (e p).val) := by
    filter_upwards [hnear] with q hq
    exact congrArg Subtype.val (show e q = e p from hq)
  have hzero := heq.fderiv_eq (𝕜 := ℝ)
  rw [(hasFDerivAt_const (𝕜 := ℝ) (e p).val p).fderiv] at hzero
  have hinj := A.regular_param i p hp
  change Function.Injective (fderiv ℝ (fun q => (e q).val) p) at hinj
  rw [hzero] at hinj
  obtain ⟨v,hv⟩ := exists_ne (0 : Vec l)
  exact hv (hinj (by simp))

/-- At least one positive ray misses the line through the origin with direction
`c`. This also applies to links with several connected components. -/
theorem exists_radialCone_point_line_avoids_zero (A : LinkAtlas l Γ) (hl : 0 < l)
    (hne : Γ.Nonempty) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) :
    ∃ x ∈ radialCone Γ, ∀ t : ℝ, x + t • c ≠ 0 := by
  classical
  by_contra! h
  let v := NormedSpace.normalize c
  apply A.infinite_of_pos hl hne
  apply (Set.toFinite ({v,-v} : Set (Vec d))).subset
  intro x hx
  let θ : Γ := ⟨x,hx⟩
  have hxC : x ∈ radialCone Γ := Or.inr ⟨1,θ,zero_lt_one,by simp [θ]⟩
  obtain ⟨t,ht⟩ := h x hxC
  have heq : x = (-t) • c := by simpa only [neg_smul] using eq_neg_of_add_eq_zero_left ht
  have hunit : ‖x‖ = 1 := hsphere θ
  have hn := NormedSpace.normalize_eq_self_of_norm_eq_one hunit
  rcases lt_trichotomy 0 (-t) with hp | hz | hm
  · have he : x = v := hn.symm.trans (by rw [heq, NormedSpace.normalize_smul_of_pos hp])
    exact Or.inl he
  · have hx0 : x = 0 := by rw [heq, ← hz, zero_smul]
    simp [hx0] at hunit
  · have he : x = -v := hn.symm.trans (by rw [heq, NormedSpace.normalize_smul_of_neg hm])
    exact Or.inr he

end Schauder
