import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison

/-! # The rescaled graph of a Simon annular comparison -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The graph of the rescaled normal height in the aligned coordinates. -/
def rescaledSimonGraph (θ : Γ → Vec d) (w : ℝ × Γ × Vec n → Vec d)
    (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (p.1 • θ p.2.1 + w p, p.2.2)

/-- The domain and the height of the rescaled annular comparison, with the
support equality in the original aligned coordinates. -/
structure RescaledSimonAnnulus (A : LinkAtlas l Γ) (θ : Γ → Vec d)
    (S Reg : Set (Vec d × Vec n)) (ρ E : ℝ) (W : Set (ℝ × Γ × Vec n))
    (w : ℝ × Γ × Vec n → Vec d) : Prop where
  isOpen : IsOpen W
  base_subset : closedAnnularBase 1 ⊆ W
  radial_pos : ∀ p ∈ W, 0 < p.1
  normal : ∀ p ∈ W, w p ∈ sphericalNormalFiber (range θ) ⟨θ p.2.1, mem_range_self _⟩
  chart_smooth : ∀ i : Fin A.count,
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec l × Vec n => w (p.1, A.param i p.2.1, p.2.2))
      {p | p.2.1 ∈ (A.param i).source ∧ (p.1, A.param i p.2.1, p.2.2) ∈ W}
  injOn : InjOn (rescaledSimonGraph θ w) W
  image_subset : (fun p => ρ • rescaledSimonGraph θ w p) '' W ⊆ S
  image_inter : ((fun p => ρ • rescaledSimonGraph θ w p) '' W) ∩ annularSolid ρ =
    S ∩ annularSolid ρ
  reg : S ∩ annularSolid ρ ⊆ Reg
  chart_bound :
    let C := annularChartCover A
    ∀ (i : Fin C.count) (p : ℝ × Vec l × Vec n),
      1 / 3 < p.1 → p.1 < 3 → p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ < 3 →
      let f := fun q : ℝ × Vec l × Vec n => w (q.1, A.param (C.index i) q.2.1, q.2.2)
      ‖f p‖ ≤ E ∧ ‖fderiv ℝ f p‖ ≤ E

variable {θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
  {W : Set (ℝ × Γ × Vec n)} {w : ℝ × Γ × Vec n → Vec d}

/-- The comparison height is smooth at each chart point of the open
rescaled domain. -/
theorem RescaledSimonAnnulus.chart_contDiffAt (h : RescaledSimonAnnulus A θ S Reg ρ E W w)
    (i : Fin A.count) {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source)
    (hW : (p.1, A.param i p.2.1, p.2.2) ∈ W) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vec l × Vec n => w (q.1, A.param i q.2.1, q.2.2)) p := by
  let coord (q : ℝ × Vec l × Vec n) := q.2.1
  have hq : ContinuousAt coord p := continuousAt_snd.fst
  have hchart : ContinuousAt ((A.param i) ∘ coord) p :=
    ContinuousAt.comp (f := coord) ((A.param i).continuousAt hp) hq
  let pull (q : ℝ × Vec l × Vec n) := (q.1, A.param i q.2.1, q.2.2)
  have hcont : ContinuousAt pull p :=
    continuousAt_fst.prodMk (hchart.prodMk continuousAt_snd.snd)
  apply (h.chart_smooth i).contDiffAt
  exact Filter.Eventually.and (hq ((A.param i).open_source.mem_nhds hp))
    (hcont (h.isOpen.mem_nhds hW))

/-- The unit-scale comparison domain contains the smaller radial and axial
ranges used in the derivative estimates. -/
theorem RescaledSimonAnnulus.mem_of_unit_bounds (h : RescaledSimonAnnulus A θ S Reg ρ E W w)
    {t : ℝ} {a : Γ} {z : Vec n} (ht : 1 / 3 < t) (ht' : t < 3) (hz : ‖z‖ ≤ 3) :
    (t, a, z) ∈ W := by
  apply h.base_subset
  change 1 / 4 ≤ t ∧ t ≤ 4 * 1 ∧ ‖z‖ ≤ 4 * 1
  exact ⟨by linarith only [ht], by linarith only [ht'], by linarith only [hz]⟩

private def scaleSimonBase (ρ : ℝ) (p : ℝ × Γ × Vec n) : ℝ × Γ × Vec n :=
  (ρ * p.1, p.2.1, ρ • p.2.2)

private theorem scaleSimonBase_inverse {ρ : ℝ} (hρ : ρ ≠ 0) (p : ℝ × Γ × Vec n) :
    scaleSimonBase ρ (scaleSimonBase ρ⁻¹ p) = p := by
  apply Prod.ext
  · change ρ * (ρ⁻¹ * p.1) = p.1
    rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  · change (p.2.1, ρ • ρ⁻¹ • p.2.2) = p.2
    rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- All orders of the aligned height estimate for a single rescaled graph. -/
def RescaledSimonHeightBounds (A : LinkAtlas l Γ) (w : ℝ × Γ × Vec n → Vec d)
    (bound : ℕ → ℝ → ℝ) (ε ρ σ : ℝ) : Prop :=
  let C := annularChartCover A
  ∀ m : ℕ, 2 ≤ m → ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ i : Fin C.count,
    ChartJetBound (fun p : ℝ × Vec l × Vec n => w (p.1, A.param (C.index i) p.2.1, p.2.2))
      (C.center i) (C.radius i) m γ (bound m γ * ε * ρ ^ σ)

/-- Scale Simon's actual normal height by the annulus radius, retaining the
geometry of its graph and all derivative bounds in the comparison charts. -/
theorem AnnularComparison.exists_rescaledSimonAnnulus_with_jets
    {B : Type*} {Θ : B → Γ → Vec d} {b : Vec n → B}
    {align : Vec n → (Vec d × Vec n) → Vec d × Vec n}
    {support regular : Set (Vec d × Vec n)} {τ ε σ : ℝ} {bound : ℕ → ℝ → ℝ}
    (h : AnnularComparison A Θ b align support regular τ ε σ bound)
    {y : Vec n} (hy : y ∈ ball 0 τ) {ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ / 16) :
    ∃ (W : Set (ℝ × Γ × Vec n)) (w : ℝ × Γ × Vec n → Vec d),
      RescaledSimonAnnulus A (Θ (b y)) (align y '' support) (align y '' regular)
        ρ (bound 2 (1 / 2) * ε * ρ ^ σ) W w ∧ RescaledSimonHeightBounds A w bound ε ρ σ := by
  obtain ⟨U, u, hopen, hbase, hpos, hnormal, hsmooth, hinj, himage, hinter, hreg, hjets⟩ :=
    h y hy ρ hρ hρτ
  let W := scaleSimonBase ρ ⁻¹' U
  let w (p : ℝ × Γ × Vec n) := ρ⁻¹ • u (scaleSimonBase ρ p)
  let graph (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
    (p.1 • Θ (b y) p.2.1 + u p, p.2.2)
  have hgraph (p : ℝ × Γ × Vec n) :
      ρ • rescaledSimonGraph (Θ (b y)) w p = graph (scaleSimonBase ρ p) := by
    change (ρ • (p.1 • Θ (b y) p.2.1 + ρ⁻¹ • u (scaleSimonBase ρ p)), ρ • p.2.2) =
      ((ρ * p.1) • Θ (b y) p.2.1 + u (scaleSimonBase ρ p), ρ • p.2.2)
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have himage_eq : (fun p => ρ • rescaledSimonGraph (Θ (b y)) w p) '' W = graph '' U := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨scaleSimonBase ρ p, hp, (hgraph p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨scaleSimonBase ρ⁻¹ p, ?_, ?_⟩
      · change scaleSimonBase ρ (scaleSimonBase ρ⁻¹ p) ∈ U
        rwa [scaleSimonBase_inverse hρ.ne']
      · change ρ • rescaledSimonGraph (Θ (b y)) w (scaleSimonBase ρ⁻¹ p) = graph p
        rw [hgraph, scaleSimonBase_inverse hρ.ne']
  refine ⟨W, w, ?_, hjets⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreg, ?_⟩
  · apply hopen.preimage
    unfold scaleSimonBase
    fun_prop
  · intro p hp
    have hp' : 1 / 4 ≤ p.1 ∧ p.1 ≤ 4 ∧ ‖p.2.2‖ ≤ 4 := by
      simpa only [closedAnnularBase, mem_ofPred_eq, mul_one] using hp
    change scaleSimonBase ρ p ∈ U
    apply hbase
    change ρ / 4 ≤ ρ * p.1 ∧ ρ * p.1 ≤ 4 * ρ ∧ ‖ρ • p.2.2‖ ≤ 4 * ρ
    refine ⟨?_, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hp'.1 hρ.le]
    · simpa only [mul_comm ρ 4] using mul_le_mul_of_nonneg_left hp'.2.1 hρ.le
    · rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_comm 4 ρ]
      exact mul_le_mul_of_nonneg_left hp'.2.2 hρ.le
  · intro p hp
    exact pos_of_mul_pos_right (hpos (scaleSimonBase ρ p) hp) hρ.le
  · intro p hp
    exact (sphericalNormalFiber (range (Θ (b y))) ⟨Θ (b y) p.2.1, mem_range_self _⟩).smul_mem
      _ (hnormal (scaleSimonBase ρ p) hp)
  · intro i
    let scale (p : ℝ × Vec l × Vec n) := (ρ * p.1, p.2.1, ρ • p.2.2)
    have hs : ContDiff ℝ ∞ scale := by fun_prop
    exact ((hsmooth i).comp hs.contDiffOn (fun _ hp => hp)).const_smul ρ⁻¹
  · intro p hp q hq heq
    have he : graph (scaleSimonBase ρ p) = graph (scaleSimonBase ρ q) := by
      rw [← hgraph p, ← hgraph q, heq]
    have hscaled := hinj (x₁ := scaleSimonBase ρ p) hp (x₂ := scaleSimonBase ρ q) hq he
    have hleft (x : ℝ × Γ × Vec n) : scaleSimonBase ρ⁻¹ (scaleSimonBase ρ x) = x := by
      have h' := scaleSimonBase_inverse (inv_ne_zero hρ.ne') x
      rwa [inv_inv] at h'
    rw [← hleft p, ← hleft q, hscaled]
  · rw [himage_eq]
    exact himage
  · rw [himage_eq]
    exact hinter
  · intro C i p ht ht' hq hz
    have hh := hjets 2 le_rfl (1 / 2) (by norm_num) (by norm_num) i
    have hp : 1 / 4 < p.1 ∧ p.1 < 4 ∧ p.2.1 ∈ closedBall (C.center i) (C.radius i) ∧
        ‖p.2.2‖ < 4 := ⟨by linarith only [ht], by linarith only [ht'], hq, by linarith only [hz]⟩
    have h₀ := hh.1 0 (by decide) p hp
    have h₁ := hh.1 1 (by decide) p hp
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₁
    exact ⟨h₀, h₁⟩

/-- The rescaled annulus with the low-order bounds used for horizontal inversion. -/
theorem AnnularComparison.exists_rescaledSimonAnnulus
    {B : Type*} {Θ : B → Γ → Vec d} {b : Vec n → B}
    {align : Vec n → (Vec d × Vec n) → Vec d × Vec n}
    {support regular : Set (Vec d × Vec n)} {τ ε σ : ℝ} {bound : ℕ → ℝ → ℝ}
    (h : AnnularComparison A Θ b align support regular τ ε σ bound)
    {y : Vec n} (hy : y ∈ ball 0 τ) {ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ / 16) :
    ∃ (W : Set (ℝ × Γ × Vec n)) (w : ℝ × Γ × Vec n → Vec d),
      RescaledSimonAnnulus A (Θ (b y)) (align y '' support) (align y '' regular)
        ρ (bound 2 (1 / 2) * ε * ρ ^ σ) W w := by
  obtain ⟨W, w, hw, _⟩ := h.exists_rescaledSimonAnnulus_with_jets hy hρ hρτ
  exact ⟨W, w, hw⟩

end

end Schauder.Analyticity
