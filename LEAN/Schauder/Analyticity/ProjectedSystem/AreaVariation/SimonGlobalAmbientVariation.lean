import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEmbeddedSupportChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientRetraction
import Schauder.Analyticity.Foundations.SharedAnalysis.SmoothAmbientExtension

/-! # Global ambient extensions of angular Simon variations -/

namespace Schauder.Analyticity

open Set Filter Metric
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
/-- One smooth ambient field realizes a physical velocity at every angle and
base point. Its ambient support is compact, lies in the prescribed open set,
and meets the support only over the chosen open set of parameters. -/
theorem exists_globalAmbientVariation (h : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (V : Point n → Γ → Vec (d+n))
    (hV : ∀ i : Fin A.count, ContDiffOn ℝ ∞
      (fun w : Point n × Vec l => V w.1 (A.param i w.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (hc : HasCompactSupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2))
    {B : Set (SimonAnnularCenter n τ × Γ)} (hB : IsOpen B)
    (hsB : tsupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2) ⊆ B)
    {W : Set (Vec (d+n))} (hW : IsOpen W)
    (hsW : P.ambientParametrization '' tsupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2) ⊆ W) :
    ∃ X : Vec (d+n) → Vec (d+n), ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ z : SimonAnnularCenter n τ × Γ, X (P.ambientParametrization z) = V z.1.val z.2) ∧
      tsupport X ⊆ W ∧ (weight M).support ∩ tsupport X ⊆ P.ambientParametrization '' B := by
  let Y := SimonAnnularCenter n τ × Γ
  let F := P.ambientParametrization
  let j := P.supportParametrization
  have hj := h.isOpenEmbedding_supportParametrization hk
  apply exists_smooth_ambient_extension_of_openEmbedding j hj _ hc hB hsB hW hsW
  intro z₀ _
  obtain ⟨i,hi⟩ := A.covers z₀.2
  let T := simonEuclideanChartCoords n hk
  let a (z : Y) := T.symm (z.1.val,(A.param i).symm z.2)
  let e := P.euclideanSupportChart hk z₀.1 i hj
  let Ω := simonEuclideanChartSource A n τ hk i
  let f := P.euclideanLinkChart hk i
  let g := fun w => (e w).val
  let v' (w : Vec (k+n)) := V (T w).1 (A.param i (T w).2)
  obtain ⟨hΩ,hopen,heq,_,hsm,hrank⟩ := h.euclideanSupportChart_properties hk z₀.1 i
  change e.source = Ω at hΩ
  change EqOn g f Ω at heq
  have hrep (z : Y) (hz : z.2 ∈ (A.param i).target) :
      a z ∈ Ω ∧ g (a z) = F z ∧ v' (a z) = V z.1.val z.2 := by
    have ha : T (a z) = (z.1.val, (A.param i).symm z.2) := T.apply_symm_apply _
    have hsrc : a z ∈ Ω := by
      change T (a z) ∈ (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source
      rw [ha]
      exact ⟨z.1.property,(A.param i).map_target hz⟩
    refine ⟨hsrc, (heq hsrc).trans ?_, ?_⟩
    · change (splitCoords d n).symm (simonSlicePoint v P.height P.gauge (T (a z)).1 (A.param i (T (a z)).2)) = _
      rw [ha, (A.param i).right_inv hz]
      rfl
    · simp only [v',ha,(A.param i).right_inv hz]
  have hz₀ := hrep z₀ hi
  have hder := (heq.eventuallyEq_of_mem (hopen.mem_nhds hz₀.1)).fderiv_eq (𝕜 := ℝ)
  have hInj : Function.Injective (fderiv ℝ g (a z₀)) := by
    rw [hder]
    exact (hrank (a z₀) hz₀.1).1
  obtain ⟨R',U,hU,_,hR,hsR,hRF⟩ := exists_smooth_ambient_chartCoordinates e
    (hΩ ▸ hsm.congr heq) (hΩ ▸ hz₀.1) hInj
  have hv' : ContDiffOn ℝ ∞ v' Ω :=
    (hV i).comp T.contDiff.contDiffOn (fun _ hw => hw)
  have hS := hj.isOpenMap {z : Y | z.2 ∈ (A.param i).target} ((A.param i).open_target.preimage continuous_snd)
  obtain ⟨O,hO,hOeq⟩ := isOpen_induced_iff.mp hS
  have hO₀ : F z₀ ∈ O := by
    change j z₀ ∈ (Subtype.val : (weight M).support → _) ⁻¹' O
    rw [hOeq]
    exact mem_image_of_mem _ hi
  have hU₀ : U ∈ 𝓝 (F z₀) := hz₀.2.1 ▸ hU
  refine ⟨U ∩ O, inter_mem hU₀ (hO.mem_nhds hO₀), v' ∘ R',
    ((hv'.comp hsR (hΩ ▸ hR)).mono inter_subset_left), ?_⟩
  intro z hz
  have hm : j z ∈ j '' {w : Y | w.2 ∈ (A.param i).target} := by
    rw [← hOeq]
    exact hz.2
  obtain ⟨w,hw,hwe⟩ := hm
  have hzT : z.2 ∈ (A.param i).target := hj.injective hwe ▸ hw
  obtain ⟨has,hgf,hv⟩ := hrep z hzT
  change v' (R' (F z)) = V z.1.val z.2
  have hua : g (a z) ∈ U := hgf ▸ hz.1
  rw [← hgf,hRF _ (hΩ ▸ has) hua]
  exact hv

end SimonPhysicalSlice.EmbeddedRegularSlice

end Schauder.Analyticity
