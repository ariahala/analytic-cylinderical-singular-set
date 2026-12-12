import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientRetraction
import Schauder.Analyticity.Foundations.SharedAnalysis.SmoothAmbientExtension

/-! # Compact smooth ambient extensions of regular chart variations -/

namespace Schauder.Analyticity

open Filter Set Function
open scoped ContDiff Topology Manifold

variable {N D : ℕ} {S : Set (Vec D)}

/-- A compactly supported smooth chart variation extends to a compactly supported
smooth ambient field. Its support can be confined to any prescribed open
neighborhood of the chart support, and can meet the surface only in this chart. -/
theorem exists_smooth_ambient_variation (e : OpenPartialHomeomorph (Vec N) S)
    (hsm : ContDiffOn ℝ ∞ (fun a => (e a).val) e.source)
    (hi : ∀ a ∈ e.source, Function.Injective (fderiv ℝ (fun z => (e z).val) a))
    {V : Vec N → Vec D} (hV : ContDiffOn ℝ ∞ V e.source) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ e.source) {W : Set (Vec D)} (hW : IsOpen W)
    (hKW : (fun a => (e a).val) '' tsupport V ⊆ W) :
    ∃ X : Vec D → Vec D, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      EqOn (fun a => X (e a).val) V e.source ∧ tsupport X ⊆ W ∧
      tsupport X ∩ S ⊆ (fun a => (e a).val) '' e.source := by
  classical
  let F := fun a => (e a).val
  let K := F '' tsupport V
  have hK : IsCompact K := hc.image_of_continuousOn (hsm.continuousOn.mono hs)
  obtain ⟨O,hO,hOT⟩ := isOpen_induced_iff.mp e.open_target
  have hKO : K ⊆ O := by
    rintro y ⟨a,ha,rfl⟩
    have hh := e.map_source (hs ha)
    rwa [← hOT] at hh
  obtain ⟨X,hX,hXc,heq,hXL⟩ := exists_smooth_ambient_extension_of_local (A := e.source)
    (f := F) (V := V) hK (hW.inter hO) (subset_inter hKW hKO)
    (fun a _ ha => ⟨a,subset_tsupport V ha,rfl⟩) (by
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨R,U,hU,_,hR,hsR,hRF⟩ := exists_smooth_ambient_chartCoordinates e hsm (hs hp) (hi _ (hs hp))
      exact ⟨U,hU,V ∘ R,hV.comp hsR hR,fun a ha hy => congrArg V (hRF a ha hy)⟩)
  refine ⟨X,hX,hXc,heq,hXL.trans inter_subset_left,?_⟩
  rintro y ⟨hy,hyS⟩
  have ho : (⟨y,hyS⟩ : S) ∈ e.target := by rw [← hOT]; exact (hXL hy).2
  exact ⟨e.symm ⟨y,hyS⟩,e.map_target ho,congrArg Subtype.val (e.right_inv ho)⟩

end Schauder.Analyticity
