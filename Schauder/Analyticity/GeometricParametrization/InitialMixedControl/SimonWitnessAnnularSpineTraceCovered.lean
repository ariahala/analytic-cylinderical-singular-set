import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessAnnularSpineTrace
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily

/-! # The translation trace for the solved Simon annuli -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R η δ C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {raw : ∀ c : SimonAnnularCenter n τ, SimonAnnularGraph chart M Φ b bounds ε σ c.val}

/-- The trial margin at the center of a solved annulus bounds the physical
translation relative to the underlying singular spine. -/
theorem SimonAnnularSliceFamily.center_norm_sub_le_radius
    (F : SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw)
    {G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)}
    (hG : ∀ c, EqOn G (physicalAnnularGauge c.val (Φ c.val.2) (F.solved c).gauge)
      (physicalAnnularBaseBall c.val))
    {y : Vec n} (hy : y ∈ ball 0 τ) {r : ℝ} (hr : r ∈ Ioo 0 (τ/16)) :
    ‖(G (r, y)).1 - Φ y‖ ≤ r * (R/8) := by
  let c : SimonAnnularCenter n τ := ⟨(r, y), ⟨hr, hy⟩⟩
  let e : Point n := (1, 0)
  have he : e ∈ ball ((1, 0) : Point n) (1/8) := mem_ball_self (by norm_num)
  have hnorm := ((F.solved c).solved e
    (closedBall_subset_unitAnnulusNormalizedBase n (ball_subset_closedBall he))).trial_le
  have hp : spineRescale y r e = (r, y) := by
    simp only [e, spineRescale, mul_one, smul_zero, add_zero]
  have hmem : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hr.1 (by norm_num))
  have hval : G (r, y) = (Φ y + r • ((F.solved c).gauge e).1, ((F.solved c).gauge e).2) := by
    refine (hG c hmem).trans ?_
    change physicalAnnularGauge c.val (Φ y) (F.solved c).gauge (r, y) = _
    rw [← hp]
    exact physicalAnnularGauge_spineRescale hr.1.ne' (Φ y) (F.solved c).gauge e
  rw [hval]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
  exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hnorm) hr.1.le

/-- The center of the glued physical slice tends radially to the spine graph. -/
theorem SimonAnnularSliceFamily.center_radial_trace
    (F : SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw)
    {G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)}
    (hG : ∀ c, EqOn G (physicalAnnularGauge c.val (Φ c.val.2) (F.solved c).gauge)
      (physicalAnnularBaseBall c.val))
    {y : Vec n} (hy : y ∈ ball 0 τ) :
    Tendsto (fun r : ℝ => (G (r, y)).1) (𝓝[Ioo 0 (τ/16)] 0) (𝓝 (Φ y)) :=
  tendsto_radialTrace_of_norm_sub_le_mul
    (fun _ hr => F.center_norm_sub_le_radius hG hy hr)

/-- A uniform radial derivative and the original Simon graph bound yield the
inhomogeneous center estimate, independent of the annular trial radius. -/
theorem SimonAnnularSliceFamily.center_norm_le_of_radialDerivative
    (F : SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw)
    {G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)}
    (hG : ∀ c, EqOn G (physicalAnnularGauge c.val (Φ c.val.2) (F.solved c).gauge)
      (physicalAnnularBaseBall c.val))
    {K L : ℝ} (hs : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ)
    (hSmooth : ContDiffOn ℝ ∞ G (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val))
    {y : Vec n} (hy : y ∈ ball 0 τ)
    (hD : ∀ r ∈ Ioo 0 (τ/16), ‖fderiv ℝ (Prod.fst ∘ G) (r, y) ((1, 0) : Point n)‖ ≤ L)
    {r : ℝ} (hr : r ∈ Ioo 0 (τ/16)) :
    ‖(G (r, y)).1‖ ≤ K * ε + L * r := by
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 (τ/16)) :
      DifferentiableAt ℝ (Prod.fst ∘ G) (t, y) := by
    have hmem : ((t, y) : Point n) ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val :=
      simonBase_subset_iUnion_physicalAnnularBaseBall τ ⟨ht, hy⟩
    have ho := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
    exact (hSmooth.fst.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)
  have h := norm_translation_le_of_radialTrace hr (F.center_radial_trace hG hy) hdiff hD
  have hΦ := hs.graph_bound y (ball_subset_ball (show τ ≤ 2*τ by linarith only [hτ]) hy)
  exact h.trans (add_le_add hΦ le_rfl)

end Schauder.Analyticity
