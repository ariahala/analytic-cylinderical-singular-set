import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientVariation

/-! # Ambient test fields for compactly supported variations on subcharts -/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology

variable {N D : ℕ} {S : Set (Vec D)}

/-- A variation defined smoothly only on the parameter domain and supported
there in a compact subset of an open subchart has a smooth compact ambient
extension. Its topological support on the surface is confined to that subchart. -/
theorem exists_smooth_ambient_variation_on_subchart (e : OpenPartialHomeomorph (Vec N) S)
    (hsm : ContDiffOn ℝ ∞ (fun a => (e a).val) e.source)
    (hi : ∀ a ∈ e.source, Function.Injective (fderiv ℝ (fun z => (e z).val) a))
    {V : Vec N → Vec D} (hV : ContDiffOn ℝ ∞ V e.source) {K B : Set (Vec N)}
    (hK : IsCompact K) (hs : tsupport V ∩ e.source ⊆ K) (hKB : K ⊆ B)
    (hB : IsOpen B) (hBs : B ⊆ e.source) :
    ∃ X : Vec D → Vec D, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      EqOn (fun a => X (e a).val) V e.source ∧
      S ∩ tsupport X ⊆ (fun a => (e a).val) '' B ∧
      ∀ a ∈ e.source, (fderiv ℝ X (e a).val).comp (fderiv ℝ (fun z => (e z).val) a) = fderiv ℝ V a := by
  classical
  let V₀ := e.source.indicator V
  have hV₀ : EqOn V₀ V e.source := fun z hz => indicator_of_mem hz _
  have hs₀ : tsupport V₀ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    by_cases he : z ∈ e.source
    · exact hs ⟨subset_tsupport V (fun hv => hz ((hV₀ he).trans hv)),he⟩
    · exact (hz (indicator_of_notMem he _)).elim
  have hc : HasCompactSupport V₀ := hK.of_isClosed_subset (isClosed_tsupport _) hs₀
  have hVo : ContDiffOn ℝ ∞ V₀ e.source := hV.congr hV₀
  obtain ⟨W,hW,hWe⟩ := isOpen_induced_iff.mp (e.isOpen_image_of_subset_source hB hBs)
  let f := fun a => (e a).val
  have hKW : f '' tsupport V₀ ⊆ W := by
    rintro _ ⟨a,ha,rfl⟩
    change e a ∈ (Subtype.val : S → Vec D) ⁻¹' W
    rw [hWe]
    exact mem_image_of_mem _ (hKB (hs₀ ha))
  obtain ⟨X,hX,hXc,hXeq,hXW,_⟩ := exists_smooth_ambient_variation e hsm hi hVo hc
    (hs₀.trans (hKB.trans hBs)) hW hKW
  have hag : EqOn (X ∘ f) V e.source := hXeq.trans hV₀
  refine ⟨X,hX,hXc,hag,?_,?_⟩
  · rintro y ⟨hy,hys⟩
    have hT : (⟨y,hy⟩ : S) ∈ e '' B := by rw [← hWe]; exact hXW hys
    obtain ⟨a,ha,he⟩ := hT
    exact ⟨a,ha,congrArg Subtype.val he⟩
  · intro a ha
    have hfa : DifferentiableAt ℝ f a := (hsm.contDiffAt (e.open_source.mem_nhds ha)).differentiableAt (by simp)
    rw [← fderiv_comp a (hX.differentiable (by simp) (f a)) hfa]
    exact (hag.eventuallyEq_of_mem (e.open_source.mem_nhds ha)).fderiv_eq

end Schauder.Analyticity
