import Schauder.Geometry.Link.Charts.LinkCharts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Finite precompact localization of a compact link. -/

namespace Schauder

open Set Metric Filter TopologicalSpace
open scoped ContDiff SchwartzMap Topology

/-- The images of finitely many chart balls cover the link, with a prescribed
enlargement of each closed ball contained in its chart source. -/
theorem LinkAtlas.exists_finite_precompact_chart_ball_cover
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (k : ℕ) (i : Fin k → Fin A.count) (x : Fin k → Vec l) (r : Fin k → ℝ),
      (∀ j, 0 < r j ∧ closedBall (x j) (M * r j) ⊆ (A.param (i j)).source) ∧
      ∀ θ : Γ, ∃ j, θ ∈ A.param (i j) '' ball (x j) (r j) := by
  classical
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  choose i hi using A.covers
  let c (θ : Γ) := (A.param (i θ)).symm θ
  have hc (θ : Γ) : c θ ∈ (A.param (i θ)).source :=
    (A.param (i θ)).map_target (hi θ)
  have hchoose (θ : Γ) : ∃ r : ℝ, 0 < r ∧
      closedBall (c θ) (M * r) ⊆ (A.param (i θ)).source := by
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp (A.param (i θ)).open_source _ (hc θ)
    refine ⟨ε / (2 * M), div_pos hε (by positivity), ?_⟩
    apply Subset.trans (closedBall_subset_ball ?_) hεsub
    calc
      M * (ε / (2 * M)) = ε / 2 := by field_simp
      _ < ε := div_lt_self hε one_lt_two
  choose r hr hlarge using hchoose
  let U (θ : Γ) := A.param (i θ) '' ball (c θ) (r θ)
  have hsmall (θ : Γ) : ball (c θ) (r θ) ⊆ (A.param (i θ)).source :=
    ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (le_mul_of_one_le_left (hr θ).le hM)).trans (hlarge θ))
  have hUopen (θ : Γ) : IsOpen (U θ) :=
    (A.param (i θ)).isOpen_image_of_subset_source isOpen_ball (hsmall θ)
  have hcover : (univ : Set Γ) ⊆ ⋃ θ : Γ, U θ := by
    intro θ _
    exact mem_iUnion.mpr
      ⟨θ, c θ, mem_ball_self (hr θ), (A.param (i θ)).right_inv (hi θ)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  let e := Fintype.equivFin {θ : Γ // θ ∈ s}
  refine ⟨Fintype.card {θ : Γ // θ ∈ s}, fun j => i (e.symm j), fun j => c (e.symm j),
    fun j => r (e.symm j), fun j => ⟨hr (e.symm j), hlarge (e.symm j)⟩, ?_⟩
  intro θ
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ θ))
  obtain ⟨hzs, hθ⟩ := mem_iUnion.mp hz
  refine ⟨e ⟨z, hzs⟩, ?_⟩
  simpa only [e.symm_apply_apply] using hθ

noncomputable section

private def complexChartBump {l : ℕ} {x : Vec l} (b : ContDiffBump x) : 𝓢(Vec l, ℂ) :=
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private theorem tsupport_complexChartBump {l : ℕ} {x : Vec l} (b : ContDiffBump x) :
    tsupport (complexChartBump b) = closedBall x b.rOut := by
  have hS : Function.support (fun y : Vec l => (b y : ℂ)) = Function.support ⇑b := by
    ext y
    change (b y : ℂ) ≠ 0 ↔ b y ≠ 0
    exact not_congr Complex.ofReal_eq_zero
  change closure (Function.support (fun y : Vec l => (b y : ℂ))) = _
  rw [hS]
  exact b.tsupport_eq

private theorem complexChartBump_one {l : ℕ} {x y : Vec l} (b : ContDiffBump x)
    (hy : y ∈ closedBall x b.rIn) : complexChartBump b y = 1 := by
  change (b y : ℂ) = 1
  rw [b.one_of_mem_closedBall hy, Complex.ofReal_one]

private theorem norm_complexChartBump_le_one {l : ℕ} {x : Vec l} (b : ContDiffBump x)
    (y : Vec l) : ‖complexChartBump b y‖ ≤ 1 := by
  change ‖(b y : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
  exact b.le_one

/-- The innermost cutoff is one on the chart ball. Each successive cutoff is
one on a neighborhood of the support of the previous one. -/
theorem exists_nested_schwartz_chart_cutoffs {l : ℕ} (x : Vec l) {r : ℝ} (hr : 0 < r) :
    ∃ φ ψ χ : 𝓢(Vec l, ℂ),
      (∀ y ∈ closedBall x r, φ y = 1) ∧
      tsupport φ = closedBall x (2 * r) ∧ HasCompactSupport φ ∧
      tsupport ψ = closedBall x (4 * r) ∧ tsupport χ = closedBall x (6 * r) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x (4 * r)) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport ψ), χ y = 1) ∧
      (∀ y, ‖φ y‖ ≤ 1 ∧ ‖ψ y‖ ≤ 1 ∧ ‖χ y‖ ≤ 1) := by
  let bφ : ContDiffBump x := ⟨r, 2 * r, hr, by linarith⟩
  let bψ : ContDiffBump x := ⟨3 * r, 4 * r, by positivity, by linarith⟩
  let bχ : ContDiffBump x := ⟨5 * r, 6 * r, by positivity, by linarith⟩
  let φ := complexChartBump bφ
  let ψ := complexChartBump bψ
  let χ := complexChartBump bχ
  have hφ : tsupport φ = closedBall x (2 * r) := tsupport_complexChartBump bφ
  have hψ : tsupport ψ = closedBall x (4 * r) := tsupport_complexChartBump bψ
  have hχ : tsupport χ = closedBall x (6 * r) := tsupport_complexChartBump bχ
  have hφc : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    rw [hφ]
    exact isCompact_closedBall _ _
  refine ⟨φ, ψ, χ, fun _ hy => complexChartBump_one bφ hy, hφ, hφc, hψ, hχ,
    ?_, ?_, fun y => ⟨norm_complexChartBump_le_one bφ y, norm_complexChartBump_le_one bψ y,
      norm_complexChartBump_le_one bχ y⟩⟩
  · have h : ball x (3 * r) ∈ 𝓝ˢ (tsupport φ) := by
      rw [hφ]
      exact isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by linarith))
    filter_upwards [h] with y hy
    exact ⟨complexChartBump_one bψ (ball_subset_closedBall hy),
      ball_subset_closedBall (ball_subset_ball (by linarith : 3 * r ≤ 4 * r) hy)⟩
  · have h : ball x (5 * r) ∈ 𝓝ˢ (tsupport ψ) := by
      rw [hψ]
      exact isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by linarith))
    filter_upwards [h] with y hy
    exact complexChartBump_one bχ (ball_subset_closedBall hy)

end

end Schauder
