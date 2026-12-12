import Schauder.Geometry.Link.Charts.LinkCharts
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientRetraction
import Schauder.Analyticity.Foundations.SharedAnalysis.SmoothAmbientExtension

/-! # Ambient extensions of smooth angular test fields -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- A chart-smooth angular field on a compact regular link has a compactly
supported smooth ambient extension in any prescribed neighborhood of the link. -/
theorem LinkAtlas.exists_smooth_ambient_extension (A : LinkAtlas l Γ) (W : Γ → Vec d)
    (hW : ∀ i, ContDiffOn ℝ ∞ (fun p => W (A.param i p)) (A.param i).source)
    {O : Set (Vec d)} (hO : IsOpen O) (hΓO : Γ ⊆ O) :
    ∃ X : Vec d → Vec d, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ θ : Γ, X θ.val = W θ) ∧ tsupport X ⊆ O := by
  obtain ⟨X, hX, hXc, hXeq, hXs⟩ := exists_smooth_ambient_extension_of_local
    (f := (Subtype.val : Γ → Vec d)) (V := W) (A := univ)
    A.compact_link hO hΓO (fun θ _ _ => θ.property) (by
      intro y hy
      let θ : Γ := ⟨y, hy⟩
      obtain ⟨i, hi⟩ := A.covers θ
      let e := A.param i
      let p := e.symm θ
      have hp : p ∈ e.source := e.map_target hi
      have hθ : e p = θ := e.right_inv hi
      obtain ⟨R, U, hU, _, hRsrc, hRsm, hRid⟩ := exists_smooth_ambient_chartCoordinates e
        (contDiffOn_infty.mpr (A.smooth_param i)) hp (A.regular_param i p hp)
      obtain ⟨V, hV, hVtgt⟩ := isOpen_induced_iff.mp e.open_target
      have hyV : y ∈ V := by
        change θ ∈ (Subtype.val : Γ → Vec d) ⁻¹' V
        rw [hVtgt]
        exact hi
      have hyU : U ∈ 𝓝 y := by simpa only [hθ] using hU
      refine ⟨U ∩ V, inter_mem hyU (hV.mem_nhds hyV), (fun w => W (e (R w))),
        (hW i).comp (hRsm.mono inter_subset_left) (hRsrc.mono_left inter_subset_left), ?_⟩
      intro ξ _ hξ
      have hξtgt : ξ ∈ e.target := by rw [← hVtgt]; exact hξ.2
      let q := e.symm ξ
      have hq : q ∈ e.source := e.map_target hξtgt
      have hξeq : e q = ξ := e.right_inv hξtgt
      have hRq : R ξ.val = q := by
        have hqU : (e q).val ∈ U := by rw [hξeq]; exact hξ.1
        simpa only [hξeq] using hRid q hq hqU
      change W (e (R ξ.val)) = W ξ
      rw [hRq, hξeq])
  exact ⟨X, hX, hXc, fun θ => hXeq (mem_univ θ), hXs⟩

end Schauder.Analyticity
