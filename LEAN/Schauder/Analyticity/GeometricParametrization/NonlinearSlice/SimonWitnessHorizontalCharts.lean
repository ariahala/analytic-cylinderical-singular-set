import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalThreshold
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalRegular

/-! # From Simon's annular witness to the horizontal charts of Lemma 2.7 -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

noncomputable section
variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 900000 in
/-- A uniform excess threshold makes every chosen rescaled annular height horizontally
invertible. The rotation and the low-order aligned error obey the same threshold. -/
theorem SimonLinkFamilyAgreement.exists_horizontalErrorThreshold
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
        (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ),
        0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ →
        ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
        let L := fderiv ℝ Φ y
        let Θ := linkDirection (v (b y).val)
        let align := fun x : Vec d × Vec n => inverseSpineRotation L (x - (Φ y, y))
        ∀ W w, RescaledSimonAnnulus A Θ (align '' (splitCoords d n '' (weight M).support))
          (align '' (splitCoords d n '' regularSet (k+n) (weight M).support)) ρ
          (bound 2 (1/2) * ε * ρ ^ σ) W w →
          WitnessErrorSmall (annularChartCover A) (witnessRotatedGraphError (spineRotationCLM L) Θ w)
            (min (1/2) (δ/2)) ∧
          WitnessErrorSmall (annularChartCover A) (witnessRotatedGraphError (spineRotationCLM L) Θ 0)
            (min (1/2) (δ/2)) ∧ ‖spineRotationCLM L - 1‖ ≤ 1/8 ∧ bound 2 (1/2) * ε * ρ ^ σ ≤ 1/8 := by
  let C := annularChartCover A
  let a := min (1/2 : ℝ) (δ/2)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  obtain ⟨B, hB, hBD⟩ := C.exists_bound_norm_fderiv_param
  let s := min (1/8 : ℝ) (a / (3*B+13))
  have hpos : 0 < 3*B+13 := by positivity
  have hs : 0 < s := lt_min (by norm_num) (div_pos ha hpos)
  have hs₈ : s ≤ 1/8 := min_le_left _ _
  have hcoef : (3*B+13)*s ≤ a := by
    rw [mul_comm (3*B+13) s]
    exact (le_div_iff₀ hpos).mp (min_le_right _ _)
  obtain ⟨r, hr, _, hlink⟩ := chart.exists_ball_linkDirection_sub_lt C hsphere hs
  obtain ⟨ε₀, hε₀, hthreshold⟩ := exists_simonHorizontalInputThreshold (l := l) (k := k) d n K hK bound hr hs
  refine ⟨ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b U v hσ hτ hτ₁ hε hε' hSimon hagree y hy ρ hρ hρτ
  dsimp only
  intro W w hw
  obtain ⟨hb, hL, hscaled⟩ := hthreshold chart M Φ b σ τ ε hσ hτ hτ₁ hε hε' hSimon y hy ρ hρ hρτ
  let Θ := linkDirection (v (b y).val)
  let L := fderiv ℝ Φ y
  have heq := hagree.height_eq y (ball_subset_ball (by linarith : τ ≤ 2*τ) hy)
  have both (j : Fin C.count) (p : ℝ × Vec l × Vec n) (ht : p.1 ∈ Ioo (1/3) 3)
      (hq : p.2.1 ∈ closedBall (C.center j) (C.radius j)) (hz : ‖p.2.2‖ < 3) :
      ∀ u : ℝ × Γ × Vec n → Vec d,
        let f := fun q : ℝ × Vec l × Vec n => u (q.1, A.param (C.index j) q.2.1, q.2.2)
        ContDiffAt ℝ ∞ f p → ‖f p‖ ≤ s → ‖fderiv ℝ f p‖ ≤ s →
        let e := witnessErrorChart A (C.index j) (witnessRotatedGraphError (spineRotationCLM L) Θ u)
        ContDiffAt ℝ ∞ e p ∧ ‖e p‖ ≤ a ∧ ‖fderiv ℝ e p‖ ≤ a := by
    intro u f hf hv hd
    have hq₂ := closedBall_subset_closedBall (by linarith only [(C.good j).1] :
      C.radius j ≤ 2*C.radius j) hq
    have hp := (C.good j).2 hq₂
    have hbase := (contDiffOn_infty.mpr (A.smooth_param (C.index j))).contDiffAt
      ((A.param (C.index j)).open_source.mem_nhds hp)
    have hΘ : Θ = linkDirection (chart.height (b y)).val := by rw [heq]
    have hsub := (contDiffOn_linkDirection_sub (chart.height (b y)) hsphere (C.index j)).contDiffAt
      ((A.param (C.index j)).open_source.mem_nhds hp)
    have ht' : ‖p.1‖ ≤ 3 := by rw [Real.norm_eq_abs, abs_of_pos (by linarith only [ht.1])]; exact ht.2.le
    obtain ⟨h₀, h₁⟩ := hlink (b y) hb j p.2.1 hq₂
    obtain ⟨hsm, hv, hd⟩ := witnessRotatedGraphError_chart_bound A (C.index j) (spineRotationCLM L)
      Θ u p hs.le (by linarith only [hs₈]) hB hL ht' hz.le (hsphere _) hbase (hBD _ _ hq₂)
      (by simpa only [hΘ] using hsub) (by simpa only [hΘ] using h₀.le) (by simpa only [hΘ] using h₁.le) hf hv hd
    exact ⟨hsm, hv.trans hcoef, hd.trans hcoef⟩
  refine ⟨?_, ?_, hL.trans hs₈, hscaled.trans hs₈⟩
  · intro j p ht hq hz
    obtain ⟨hw₀, hw₁⟩ := hw.chart_bound j p ht.1 ht.2 hq hz
    have hp := (C.good j).2 (closedBall_subset_closedBall
      (by linarith only [(C.good j).1] : C.radius j ≤ 2 * C.radius j) hq)
    exact both j p ht hq hz w
      (hw.chart_contDiffAt (C.index j) hp (hw.mem_of_unit_bounds ht.1 ht.2 hz.le))
      (hw₀.trans hscaled) (hw₁.trans hscaled)
  · intro j p ht hq hz
    apply both j p ht hq hz 0 contDiffAt_const
    · simpa only [Pi.zero_apply, norm_zero] using hs.le
    · change ‖fderiv ℝ (fun _ : ℝ × Vec l × Vec n => (0 : Vec d)) p‖ ≤ s
      rw [fderiv_const_apply, norm_zero]
      exact hs.le

set_option maxHeartbeats 900000 in
/-- Choose the open chart neighborhoods before the horizontal tolerance.
Each sufficiently small Simon witness then gives one physical perturbation
on every rescaled annulus. Its chart pullbacks satisfy the smoothness and
C¹ bounds used by the angular-overlap theorem, and it parametrizes the
original support with regular image on the inner unit annulus. -/
theorem SimonLinkFamilyAgreement.exists_unitAnnulusHorizontalCharts
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    ∃ (D : AnnularChartCover A) (G : Fin D.count → Set (ℝ × Vec l × Vec n)),
      (∀ j, IsOpen (G j)) ∧ (∀ j, unitAnnulusClosedChartCore D j (1/2) 2 1 ⊆ G j) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
          (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ),
          0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
          SimonLinkFamilyAgreement chart U v b τ →
          ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
            ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
              (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h δ) ∧
              IsHorizontalSimonPatch A (linkDirection (v (b y).val)) (fderiv ℝ Φ y)
                (Φ y, y) (splitCoords d n '' (weight M).support)
                (splitCoords d n '' regularSet (k+n) (weight M).support) ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
              ∀ p : UnitAnnulusPhysicalBase Γ n, p.1 ∈ Icc (3/4) (3/2) → ‖p.2.2‖ ≤ 1 →
                (Φ y, y) + ρ • unitAnnulusHorizontalGraph h p ∈
                  splitCoords d n '' regularSet (k+n) (weight M).support := by
  let C := annularChartCover A
  obtain ⟨D, parent, hidx, hcore⟩ := C.exists_inner_horizontal_cover n
  refine ⟨D, fun j => witnessHorizontalDomain C (parent j), fun j => isOpen_witnessHorizontalDomain _ _,
    hcore, ?_⟩
  intro δ hδ
  obtain ⟨ε₀, hε₀, hthreshold⟩ := exists_horizontalErrorThreshold chart n hsphere K hK bound hδ
  refine ⟨ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b U v hσ hτ hτ₁ hε hε' hSimon hagree y hy ρ hρ hρτ
  obtain ⟨W, w, hw⟩ := (hagree.annular hSimon).exists_rescaledSimonAnnulus hy hρ hρτ
  let E := witnessRotatedGraphError (spineRotationCLM (fderiv ℝ Φ y)) (linkDirection (v (b y).val)) w
  let a := min (1/2 : ℝ) (δ/2)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  obtain ⟨he, _, _, hscaled⟩ := hthreshold σ τ ε M Φ b U v hσ hτ hτ₁ hε hε' hSimon hagree
    y hy ρ hρ hρτ W w hw
  have ha₂ : a ≤ 1/2 := min_le_left _ _
  have hax := he.axial ha₂
  refine ⟨witnessHorizontalHeight E, fun j => ?_, hw.isHorizontalSimonPatch hax, ?_⟩
  · rw [hidx j]
    apply (witnessHorizontalHeight_chartSmall he ha.le ha₂ (parent j)).mono
    linarith only [show a ≤ δ/2 from min_le_right _ _]
  · intro p ht hy'
    exact hw.horizontal_regular_of_inner_bounds hax hρ hscaled
      (fun θ => by simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere (v (b y).val) θ (hsphere θ))
      ht hy'

end
end Schauder.Analyticity
