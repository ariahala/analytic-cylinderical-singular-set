import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledAnnulusFullRank
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphOpen

/-! # Full rank of the selected annular graph from quantitative chart bounds -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k}

local instance annularRankContinuousSMul : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := by
  let _ : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  exact Prod.continuousSMul

local instance annularRankTargetContinuousSMul : ContinuousSMul ℝ (Vec d × Vec n) :=
  Prod.continuousSMul

/-- Every regular reference chart has full rank at positive radius, including
the identity axial block. -/
private theorem injective_fderiv_annularReference
    (hs : ∀ a : Γ, ‖a.val‖ = 1) {i : Fin A.count}
    {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source) (hr : 0 < p.1) :
    Function.Injective (fderiv ℝ
      (fun q : ℝ × Vec l × Vec n => (q.1 • (A.param i q.2.1).val, q.2.2)) p) := by
  let θ (x : Vec l) := (A.param i x).val
  let B (q : ℝ × Vec l × Vec n) := (q.1 • θ q.2.1, q.2.2)
  let P := (ContinuousLinearMap.fst ℝ (Vec l) (Vec n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec l × Vec n))
  let Q := (ContinuousLinearMap.snd ℝ (Vec l) (Vec n)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec l × Vec n))
  have hθ : DifferentiableAt ℝ θ p.2.1 :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by simp)
  have hθP : HasFDerivAt (fun q : ℝ × Vec l × Vec n => θ q.2.1)
      ((fderiv ℝ θ p.2.1).comp P) p := by
    change HasFDerivAt (θ ∘ P) _ p
    exact hθ.hasFDerivAt.comp p P.hasFDerivAt
  have hF : HasFDerivAt B
      ((p.1 • (fderiv ℝ θ p.2.1).comp P +
        (ContinuousLinearMap.fst ℝ ℝ (Vec l × Vec n)).smulRight (θ p.2.1)).prod Q) p :=
    (hasFDerivAt_fst.smul hθP).prodMk Q.hasFDerivAt
  have hApply (u : ℝ × Vec l × Vec n) :
      (fderiv ℝ B p) u = (u.1 • θ p.2.1 + (fderiv ℝ θ p.2.1) (p.1 • u.2.1), u.2.2) := by
    rw [hF.fderiv]
    simp [P, Q, add_comm]
  apply (injective_iff_map_eq_zero (fderiv ℝ B p)).mpr
  intro u hu
  have hCone : (fderiv ℝ (fun z : ℝ × Vec l => z.1 • θ z.2) (1, p.2.1))
      (u.1, p.1 • u.2.1) = 0 := by
    rw [A.fderiv_coneChart_apply hp]
    simpa only [hApply, Prod.fst_zero] using congrArg Prod.fst hu
  have hPair : (u.1, p.1 • u.2.1) = (0 : ℝ × Vec l) :=
    A.injective_fderiv_coneChart hs hp (hCone.trans (map_zero _).symm)
  have ha : u.1 = 0 := congrArg Prod.fst hPair
  have hv : u.2.1 = 0 :=
    (smul_eq_zero.mp (show p.1 • u.2.1 = 0 from congrArg Prod.snd hPair)).resolve_left hr.ne'
  have hz : u.2.2 = 0 := by simpa only [hApply, Prod.snd_zero] using congrArg Prod.snd hu
  exact Prod.ext ha (Prod.ext hv hz)

/-- Compact parameter cores have a positive lower bound for the reference
derivatives on the unit sphere of the chart parameter space. -/
private theorem exists_annularReference_minorant_at_chart
    (hs : ∀ a : Γ, ‖a.val‖ = 1) {i : Fin A.count} {x : Vec l} {r : ℝ}
    (hsource : closedBall x r ⊆ (A.param i).source) :
    ∃ m : ℝ, 0 < m ∧ ∀ (p : ℝ × Vec l × Vec n),
      1 / 3 ≤ p.1 → p.1 ≤ 3 → p.2.1 ∈ closedBall x r → ‖p.2.2‖ ≤ 3 →
      ∀ u, m * ‖u‖ ≤ ‖(fderiv ℝ
        (fun q : ℝ × Vec l × Vec n => (q.1 • (A.param i q.2.1).val, q.2.2)) p) u‖ := by
  let B (q : ℝ × Vec l × Vec n) := (q.1 • (A.param i q.2.1).val, q.2.2)
  let K := Icc (1 / 3 : ℝ) 3 ×ˢ (closedBall x r ×ˢ closedBall (0 : Vec n) 3)
  let S := K ×ˢ sphere (0 : ℝ × Vec l × Vec n) 1
  let f (z : (ℝ × Vec l × Vec n) × (ℝ × Vec l × Vec n)) := ‖(fderiv ℝ B z.1) z.2‖
  have hcompact : IsCompact S :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
      (isCompact_sphere _ _)
  have hcont : ContinuousOn f S := by
    intro z hz
    have hθ : ContDiffAt ℝ 1 (fun t => (A.param i t).val) z.1.2.1 :=
      (A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds (hsource hz.1.2.1))
    have hAng : ContDiffAt ℝ 1 (fun p : ℝ × Vec l × Vec n => p.2.1) z.1 :=
      contDiffAt_fst.comp z.1 contDiffAt_snd
    have hAx : ContDiffAt ℝ 1 (fun p : ℝ × Vec l × Vec n => p.2.2) z.1 :=
      contDiffAt_snd.comp z.1 contDiffAt_snd
    have hB : ContDiffAt ℝ 1 B z.1 := (contDiffAt_fst.smul (hθ.comp z.1 hAng)).prodMk hAx
    exact ((((hB.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_apply
      continuousAt_snd).norm).continuousWithinAt
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn hS hcont
    have hu : ‖z.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
    have hpos : 0 < f z := by
      have hI := injective_fderiv_annularReference hs (hsource hz.1.2.1)
        ((by norm_num : (0 : ℝ) < 1 / 3).trans_le hz.1.1.1)
      apply norm_pos_iff.mpr
      intro hzero
      have hvec := hI (hzero.trans (map_zero _).symm)
      simp only [hvec, norm_zero, zero_ne_one] at hu
    refine ⟨f z, hpos, ?_⟩
    intro p hp₁ hp₂ hp₃ hp₄ u
    have hp : p ∈ K := ⟨⟨hp₁, hp₂⟩, hp₃, by simpa only [mem_closedBall, dist_zero_right] using hp₄⟩
    by_cases h0 : u = 0
    · simp [h0]
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hunit : ‖u‖⁻¹ • u ∈ sphere (0 : ℝ × Vec l × Vec n) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
    have hle : f z ≤ f (p, ‖u‖⁻¹ • u) := hmin ⟨hp, hunit⟩
    change f z ≤ ‖(fderiv ℝ B p) (‖u‖⁻¹ • u)‖ at hle
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm] at hle
    exact (le_div_iff₀ (norm_pos_iff.mpr h0)).mp (by rwa [div_eq_mul_inv])
  · refine ⟨1, one_pos, ?_⟩
    intro p hp₁ hp₂ hp₃ hp₄ u
    exact (hS ⟨(p, (1, 0, 0)), ⟨⟨⟨hp₁, hp₂⟩, hp₃,
      by simpa only [mem_closedBall, dist_zero_right] using hp₄⟩, by
        simp [Prod.norm_mk]⟩⟩).elim

/-- A single positive minorant controls every reference chart in the
finite annular cover. -/
theorem AnnularChartCover.exists_referenceDerivative_minorant
    (C : AnnularChartCover A) (hs : ∀ a : Γ, ‖a.val‖ = 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ (i : Fin C.count) (p : ℝ × Vec l × Vec n),
      1 / 3 ≤ p.1 → p.1 ≤ 3 → p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ ≤ 3 →
      let B (q : ℝ × Vec l × Vec n) := (q.1 • (A.param (C.index i) q.2.1).val, q.2.2)
      ∀ u, m * ‖u‖ ≤ ‖(fderiv ℝ B p) u‖ := by
  classical
  have hsource (i : Fin C.count) : closedBall (C.center i) (C.radius i) ⊆
      (A.param (C.index i)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good i).1])).trans (C.good i).2
  choose b hb hminor using fun i => exists_annularReference_minorant_at_chart (n := n) hs (hsource i)
  have hnear (i : Fin C.count) : ∀ᶠ t : ℝ in 𝓝 0, |t| < b i :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (hb i))
      (fun t ht => by
        change |t| < b i
        simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr hnear)
  have hδmem : δ / 2 ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨δ / 2, by positivity, ?_⟩
  intro i p hp₁ hp₂ hp₃ hp₄ _ u
  have hbound : δ / 2 < b i := by
    simpa only [abs_of_pos (half_pos hδ)] using hball (δ / 2) hδmem i
  exact (mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)).trans (hminor i p hp₁ hp₂ hp₃ hp₄ u)

set_option maxHeartbeats 2000000 in
/-- A common positive minorant for the circular model charts gives a label
radius and a height-jet threshold for full rank of the actual controlled graph. -/
theorem NormalizedLinkChart.exists_controlledAnnulus_fullRank_of_referenceMinorant
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) {m : ℝ} (hm : 0 < m)
    (hReference : let C := annularChartCover A
      ∀ (i : Fin C.count) (p : ℝ × Vec l × Vec n), 1 / 3 < p.1 → p.1 < 3 →
        p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ < 3 →
        let B (q : ℝ × Vec l × Vec n) := (q.1 • (A.param (C.index i) q.2.1).val, q.2.2)
        ∀ u, m * ‖u‖ ≤ ‖(fderiv ℝ B p) u‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {ε σ : ℝ} {c : Point n}
      (raw : SimonAnnularGraph chart M Φ b bounds ε σ c),
      0 < c.1 → ‖(b c.2).val‖ < r → bounds 2 (1/2) * ε * c.1 ^ σ < m/2 →
      ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
        x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
          Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2)) := by
  let C := annularChartCover A
  obtain ⟨r,hr,_,hDirection⟩ := chart.exists_ball_linkDirection_sub_lt C hs (η := m/8) (by positivity)
  refine ⟨r,hr,?_⟩
  intro M Φ b bounds ε σ c raw hc hLabel hE p hp
  obtain ⟨i,x,hx,he⟩ := C.covers p.2.1
  have hxc : x ∈ closedBall (C.center i) (C.radius i) := ball_subset_closedBall hx
  have hcd : closedBall (C.center i) (C.radius i) ⊆ closedBall (C.center i) (2 * C.radius i) :=
    closedBall_subset_closedBall (by linarith only [(C.good i).1])
  have hxSource : x ∈ (A.param (C.index i)).source := (C.good i).2 (hcd hxc)
  have hDir := hDirection (b c.2) hLabel i x (hcd hxc)
  have hQuant : 4 * (m / 8) + bounds 2 (1/2) * ε * c.1 ^ σ < m := by linarith only [hE]
  let q : ℝ × Vec l × Vec n := (p.1,x,p.2.2)
  let F (z : ℝ × Vec l × Vec n) := rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height
    (z.1,A.param (C.index i) z.2.1,z.2.2)
  have hRank : Function.Injective (fderiv ℝ F q) :=
    (raw.annulus.controlled_chart_fullRank_of_firstJet_small (v := chart.height (b c.2))
      hs i (p := q) hp.1.1 hp.1.2 hxc hp.2
      (η := m / 8) (m := m) ⟨hDir.1.le,hDir.2.le⟩
      (hReference i q hp.1.1 hp.1.2 hxc hp.2) hQuant).1
  have hChart : raw.alignedChart (C.index i) = c.1 • F := rfl
  refine ⟨C.index i,x,hxSource,he,?_⟩
  change Function.Injective (fderiv ℝ (raw.alignedChart (C.index i)) q)
  rw [hChart, fderiv_const_smul_field]
  exact (smul_right_injective (Vec d × Vec n) hc.ne').comp hRank

/-- Uniform model rank from the finite link atlas gives rank of the selected
controlled graph for small labels and scaled height jets. -/
theorem NormalizedLinkChart.exists_controlledAnnulus_fullRank_of_small
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {ε σ : ℝ} {c : Point n}
      (raw : SimonAnnularGraph chart M Φ b bounds ε σ c),
      0 < c.1 → ‖(b c.2).val‖ < r → bounds 2 (1/2) * ε * c.1 ^ σ < e →
      ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
        x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
          Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2)) := by
  obtain ⟨m, hm, hRef⟩ :=
    (annularChartCover A).exists_referenceDerivative_minorant (n := n) hs
  obtain ⟨r, hr, hRank⟩ := chart.exists_controlledAnnulus_fullRank_of_referenceMinorant hs hm
    (fun i p hlo hhi hx hz => hRef i p hlo.le hhi.le hx hz.le)
  exact ⟨r, m / 2, hr, half_pos hm, hRank⟩

end Schauder.Analyticity
