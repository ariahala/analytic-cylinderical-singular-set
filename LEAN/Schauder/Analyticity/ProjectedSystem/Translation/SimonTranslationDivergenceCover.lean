import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceAreaLift
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Translation area covectors on a prescribed finite chart cover -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ContDiff NNReal Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem exists_larger_chart_radii (D : AnnularChartCover A) :
    ∃ R : Fin D.count → ℝ, ∀ i, D.radius i < R i ∧
      closedBall (D.center i) (2*R i) ⊆ (A.param (D.index i)).source := by
  choose ε he hsub using fun i => (isCompact_closedBall (D.center i) (2*D.radius i)).exists_cthickening_subset_open
    (A.param (D.index i)).open_source (D.good i).2
  refine ⟨fun i => D.radius i + ε i / 2,fun i => ⟨by linarith only [he i],?_⟩⟩
  have h := hsub i
  rw [cthickening_closedBall (he i).le (mul_nonneg (by norm_num) (D.good i).1.le)] at h
  rwa [show 2*(D.radius i + ε i / 2) = ε i + 2 * D.radius i by ring]

variable {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set ↥(linkDegreeOneSubspace A k)}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1100
set_option maxHeartbeats 5500000

private theorem exists_areaCovector_on_smaller_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1)
    (i : Fin A.count) (c : Vec l) (r R : ℝ) (hrR : r < R)
    (hSource : closedBall c R ⊆ (A.param i).source)
    {β : ℝ≥0} (hβ : β ≤ 1) (m n : ℕ) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    {V : Set E} (hV : IsOpen V) (hV₀ : (0 : E) ∈ V) (v₀ : E → NormalSection Γ) (hv₀ : v₀ 0 = 0)
    (fields :
      let Ω : Opens (Vec l) := ⟨ball c R,isOpen_ball⟩
      ∃ (X : E → CkHolderSpaceOn (m+1) β Ω (Vec d))
        (T : E → CkHolderSpaceOn (m+1) β Ω (Vec d →L[ℝ] Vec d)),
        AnalyticOnNhd ℝ X V ∧ AnalyticOnNhd ℝ T V ∧
        (∀ b ∈ V, ∀ x : Ω, X b x = linkDirection (v₀ b) (A.param i x)) ∧
        ∀ b ∈ V, ∀ x : Ω, T b x = linkPolarNormalTransportAt (v₀ b) (A.param i x)) :
    let J := SimonAreaFirstJet E n d l
    ∃ (t : ℝ) (F : J → H^{(m : ℝ)}(Vec l)), 0 < t ∧
      AnalyticOnNhd ℝ (fderiv ℝ F) (ball 0 t) ∧
      ∀ z ∈ ball (0 : J) t, ∀ x ∈ closedBall c r, ∀ a : J,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ F z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v₀ hk i x) z a := by
  intro J
  let σ := (r+R)/2
  have hrσ : r < σ := by dsimp [σ]; linarith only [hrR]
  have hσR : σ < R := by dsimp [σ]; linarith only [hrR]
  let Ω : Opens (Vec l) := ⟨ball c R,isOpen_ball⟩
  let S := ball c σ
  have hConv : Convex ℝ (Ω : Set (Vec l)) := convex_ball _ _
  have hΩK : (Ω : Set (Vec l)) ⊆ closedBall c R := ball_subset_closedBall
  have hSΩ : S ⊆ Ω := ball_subset_ball hσR.le
  obtain ⟨X,T,hX,hT,hXrep,hTrep⟩ := fields
  obtain ⟨χ,hχ,_,hOne,hCompact,hSupport⟩ :=
    (isCompact_closedBall c σ).exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen (closedBall_subset_ball hσR)
  have h := exists_analytic_simonCovariantAreaSobolev (A := A) (Ω := Ω) (E := E) (n := n) (m := m)
    (α := β) (K := closedBall c R) (S := S) (χ := χ) hsphere hk i hConv hβ hm
    (isCompact_closedBall _ _) (convex_closedBall _ _) hSource hΩK isOpen_ball hSΩ
    (hχ.of_le (by simp)) hCompact hSupport (fun x hx => (hOne x (ball_subset_closedBall hx)).self_of_nhds)
    hV hV₀ v₀ hv₀ X T hX hT hXrep hTrep
  obtain ⟨t,_,_,F,ht,_,_,_,_,hF,_,_,hEval⟩ := h
  exact ⟨t,F,ht,hF,fun z hz x hx a => hEval z hz x (closedBall_subset_ball hrσ hx) a⟩

/-- The prescribed gauge family's Sobolev area covectors evaluate exactly on
the closed cores of any prescribed cover. Enlarging each original radius
gives a compactly supported cutoff equal to one in a neighborhood of its
entire core, without changing its chart index. -/
theorem HasSimonGaugeModelGeometry.exists_translationSourceAreaLift_on_cover
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (m : ℕ) (hm : finrank ℝ (Vec l) < 2*(m : ℝ)) :
    ∃ (r : ℝ) (F : Fin D.count → 𝒥 → H^{(m : ℝ)}(Vec l)), 0 < r ∧
      (∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r)) ∧
      ∀ i (z : 𝒥), z ∈ ball (0 : 𝒥) r → ∀ x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a : 𝒥,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a := by
  classical
  obtain ⟨R,hR⟩ := exists_larger_chart_radii D
  have hpos (i : Fin D.count) : 0 < R i := (D.good i).1.trans (hR i).1
  let C : AnnularChartCover A := {
    count := D.count
    index := D.index
    center := D.center
    radius := R
    good := fun i => ⟨hpos i,(hR i).2⟩
    covers := fun θ => by
      obtain ⟨i,hi⟩ := D.covers θ
      exact ⟨i,image_mono (ball_subset_ball (hR i).1.le) hi⟩ }
  let β : ℝ≥0 := 1/2
  have hβ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  obtain ⟨V,ρ,hρ,hv₀,_,_,hAlign,hFields⟩ :=
    exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields_identifying_normalizedCharts
      C hs hk hmin hβ hβ₁ hint
  let E := ↥(linkDegreeOneSubspace A k)
  let v₀ (b : E) := holderHeightSection C (V b)
  obtain ⟨O,hO,h₀,hDom,_,hEq⟩ := hAlign chart
  obtain ⟨P,hP,hP₀,hPDom,_,hEq'⟩ := hg.exists_open_height_eq_normalizedLinkChart chart
  have hagree : v₀ =ᶠ[𝓝 0] v := by
    filter_upwards [hO.mem_nhds h₀,hP.mem_nhds hP₀] with b hb hb'
    exact (hEq ⟨b,hDom hb⟩ hb).symm.trans (hEq' ⟨b,hPDom hb'⟩ hb')
  obtain ⟨t,ht,hcovEq⟩ := exists_ball_angularFluxAreaCovector_eq_of_eventuallyEq
    (A := A) (n := n) hagree hk
  have hLocal (i : Fin D.count) : ∃ (r : ℝ) (F : 𝒥 → H^{(m : ℝ)}(Vec l)), 0 < r ∧
      AnalyticOnNhd ℝ (fderiv ℝ F) (ball 0 r) ∧
      ∀ z ∈ ball (0 : 𝒥) r, ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : 𝒥,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ F z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v₀ hk (D.index i) x) z a := by
    let Ω : Opens (Vec l) := ⟨ball (D.center i) (R i),isOpen_ball⟩
    have hΩ : (Ω : Set (Vec l)) ⊆ C.curvatureChartCore i := ball_subset_closedBall
    have hKS : closedBall (D.center i) (R i) ⊆ (A.param (D.index i)).source :=
      (closedBall_subset_closedBall (by linarith only [hpos i])).trans (hR i).2
    exact exists_areaCovector_on_smaller_closedBall hs hk (D.index i) (D.center i)
      (D.radius i) (R i) (hR i).1 hKS hβ₁.le m n hm isOpen_ball (mem_ball_self hρ) v₀ hv₀
      (hFields m i Ω hΩ (convex_ball _ _))
  choose r F hr hF hEval using hLocal
  have hCommon : ∀ᶠ z in 𝓝 (0 : 𝒥), ∀ i, z ∈ ball 0 (r i) :=
    eventually_all.2 fun i => ball_mem_nhds 0 (hr i)
  obtain ⟨r₀,hr₀,hsub⟩ := Metric.mem_nhds_iff.mp hCommon
  have hj (i : Fin D.count) : ball (0 : 𝒥) (min r₀ t) ⊆ ball 0 (r i) :=
    fun _ hz => hsub (ball_subset_ball (min_le_left _ _) hz) i
  refine ⟨min r₀ t,F,lt_min hr₀ ht,fun i => (hF i).mono (hj i),?_⟩
  intro i z hz x hx a
  exact (hEval i z (hj i hz) x hx a).trans (congrArg (fun L : 𝒥 →L[ℝ] ℝ => L a)
    (hcovEq (D.index i) x z (ball_subset_ball (min_le_right _ _) hz)).2.1)

end
end Schauder.Analyticity
