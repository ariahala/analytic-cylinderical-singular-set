import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Gluing smooth ambient extensions along a parametrized set -/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology Manifold

variable {Y : Type*} {D : ℕ}

/-- Compatible local extensions of prescribed values on a parametrized set
glue to a single smooth ambient field. Compactness of the nonzero data allows
the extension to have compact support in any given open neighborhood. -/
theorem exists_smooth_ambient_extension_of_local {f : Y → Vec D} {V : Y → Vec D}
    {A : Set Y} {K W : Set (Vec D)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hzero : ∀ a ∈ A, V a ≠ 0 → f a ∈ K)
    (hlocal : ∀ y ∈ K, ∃ U ∈ 𝓝 y, ∃ g : Vec D → Vec D,
      ContDiffOn ℝ ∞ g U ∧ ∀ a ∈ A, f a ∈ U → g (f a) = V a) :
    ∃ X : Vec D → Vec D, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      EqOn (X ∘ f) V A ∧ tsupport X ⊆ W := by
  classical
  obtain ⟨L,hLc,hKL,hLW⟩ := exists_compact_between hK hW hKW
  let t (y : Vec D) : Set (Vec D) := {w | (y ∉ L → w = 0) ∧ ∀ a ∈ A, f a = y → w = V a}
  have hconv (y : Vec D) : Convex ℝ (t y) := by
    intro u hu w hw a b _ _ hab
    constructor
    · intro hy
      rw [hu.1 hy, hw.1 hy, smul_zero, smul_zero, add_zero]
    · intro z hz hzy
      rw [hu.2 z hz hzy, hw.2 z hz hzy, ← add_smul, hab, one_smul]
  have hloc (y : Vec D) : ∃ U ∈ 𝓝 y, ∃ g : Vec D → Vec D,
      ContDiffOn ℝ ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := by
    by_cases hy : y ∈ K
    · obtain ⟨U,hU,g,hg,hagree⟩ := hlocal y hy
      have hL : interior L ∈ 𝓝 y := isOpen_interior.mem_nhds (hKL hy)
      refine ⟨U ∩ interior L, inter_mem hU hL, g, hg.mono inter_subset_left, ?_⟩
      intro z hz
      refine ⟨fun hn => (hn (interior_subset hz.2)).elim, ?_⟩
      rintro a ha rfl
      exact hagree a ha hz.1
    · refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hy,fun _ => 0,contDiffOn_const,?_⟩
      intro z hz
      refine ⟨fun _ => rfl, ?_⟩
      rintro a ha rfl
      by_contra hh
      exact hz (hzero a ha (Ne.symm hh))
  obtain ⟨X,hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, Vec D)) (n := (⊤ : ℕ∞)) hconv
    (fun y => by
      obtain ⟨U,hU,g,hg,hgt⟩ := hloc y
      exact ⟨U,hU,g,hg.contMDiffOn,hgt⟩)
  have hXL : tsupport (fun y => X y) ⊆ L := by
    apply closure_minimal _ hLc.isClosed
    intro y hy
    by_contra hn
    exact hy ((hX y).1 hn)
  exact ⟨X,X.contMDiff.contDiff,hLc.of_isClosed_subset (isClosed_tsupport _) hXL,
    fun a ha => (hX (f a)).2 a ha rfl,hXL.trans hLW⟩

/-- Local smooth pullbacks on an open embedded parameter domain can be glued
while keeping the ambient support over a prescribed open subdomain. -/
theorem exists_smooth_ambient_extension_of_openEmbedding [TopologicalSpace Y]
    {S : Set (Vec D)} (f : Y → S) (hemb : Topology.IsOpenEmbedding f) (V : Y → Vec D)
    (hc : HasCompactSupport V) {B : Set Y} (hB : IsOpen B) (hsB : tsupport V ⊆ B)
    {W : Set (Vec D)} (hW : IsOpen W) (hsW : (fun a => (f a).val) '' tsupport V ⊆ W)
    (hlocal : ∀ y ∈ tsupport V, ∃ U ∈ 𝓝 (f y).val, ∃ g : Vec D → Vec D,
      ContDiffOn ℝ ∞ g U ∧ ∀ a, (f a).val ∈ U → g (f a).val = V a) :
    ∃ X : Vec D → Vec D, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ a, X (f a).val = V a) ∧ tsupport X ⊆ W ∧ S ∩ tsupport X ⊆ (fun a => (f a).val) '' B := by
  let F := fun a => (f a).val
  let K := F '' tsupport V
  have hK : IsCompact K := hc.image (continuous_subtype_val.comp hemb.continuous)
  obtain ⟨O,hO,hOeq⟩ := isOpen_induced_iff.mp (hemb.isOpenMap B hB)
  have hKO : K ⊆ O := by
    rintro _ ⟨a,ha,rfl⟩
    change f a ∈ (Subtype.val : S → Vec D) ⁻¹' O
    rw [hOeq]
    exact mem_image_of_mem _ (hsB ha)
  obtain ⟨X,hX,hXc,heq,hs⟩ := exists_smooth_ambient_extension_of_local (f := F) (V := V)
    (A := univ) hK (hW.inter hO) (subset_inter hsW hKO)
    (fun a _ ha => ⟨a,subset_tsupport V ha,rfl⟩) (by
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨U,hU,g,hg,hagree⟩ := hlocal a ha
      exact ⟨U,hU,g,hg,fun z _ => hagree z⟩)
  refine ⟨X,hX,hXc,fun a => heq (mem_univ a),hs.trans inter_subset_left,?_⟩
  rintro y ⟨hy,hyX⟩
  have hyB : (⟨y,hy⟩ : S) ∈ f '' B := by rw [← hOeq]; exact (hs hyX).2
  obtain ⟨a,ha,hay⟩ := hyB
  exact ⟨a,ha,congrArg Subtype.val hay⟩

end Schauder.Analyticity
