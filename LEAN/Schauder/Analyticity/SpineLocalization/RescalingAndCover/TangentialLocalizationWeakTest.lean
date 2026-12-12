import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators

/-!
# Even test functions under spinal rescaling
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

/-- The open cylinder of radius `R` reflected across the spine. -/
noncomputable def doubledCylinder (n : ℕ) (R : ℝ) : TopologicalSpace.Opens (Point n) :=
  ⟨Ioo (-R) R ×ˢ Metric.ball 0 R, isOpen_Ioo.prod Metric.isOpen_ball⟩

private noncomputable def spineUnscale {n : ℕ} (y₀ : Vec n) (ρ : ℝ) (q : Point n) : Point n :=
  (ρ⁻¹ * q.1, ρ⁻¹ • (q.2 - y₀))

private theorem spineUnscale_spineRescale {n : ℕ} (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (p : Point n) :
    spineUnscale y₀ ρ (spineRescale y₀ ρ p) = p := by
  apply Prod.ext
  · change ρ⁻¹ * (ρ * p.1) = p.1
    rw [inv_mul_cancel_left₀ hρ]
  · change ρ⁻¹ • (y₀ + ρ • p.2 - y₀) = p.2
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ, one_smul]

private theorem spineRescale_spineUnscale {n : ℕ} (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (q : Point n) :
    spineRescale y₀ ρ (spineUnscale y₀ ρ q) = q := by
  apply Prod.ext
  · change ρ * (ρ⁻¹ * q.1) = q.1
    rw [mul_inv_cancel_left₀ hρ]
  · change y₀ + ρ • (ρ⁻¹ • (q.2 - y₀)) = q.2
    rw [smul_smul, mul_inv_cancel₀ hρ, one_smul, add_comm y₀, sub_add_cancel]

private theorem contDiff_spineUnscale {n : ℕ} (y₀ : Vec n) (ρ : ℝ) :
    ContDiff ℝ ∞ (spineUnscale y₀ ρ) := by
  have hr : ContDiff ℝ ∞ (fun q : Point n => ρ⁻¹ * q.1) :=
    contDiff_const.mul contDiff_fst
  have hy : ContDiff ℝ ∞ (fun q : Point n => q.2 - y₀) :=
    contDiff_snd.sub contDiff_const
  exact hr.prodMk (hy.const_smul ρ⁻¹)

private theorem mapsTo_spineRescale_doubledCylinder {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S) :
    MapsTo (spineRescale y₀ ρ) (doubledCylinder n R) (doubledCylinder n S) := by
  intro p hp
  have hR : ρ * R ≤ S := (le_add_of_nonneg_left (norm_nonneg y₀)).trans hfit
  have hp₂ : ‖p.2‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (show p.2 ∈ Metric.ball (0 : Vec n) R from hp.2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change -S < ρ * p.1
    calc
      -S ≤ -(ρ * R) := neg_le_neg hR
      _ = ρ * (-R) := (mul_neg ρ R).symm
      _ < ρ * p.1 := mul_lt_mul_of_pos_left hp.1.1 hρ
  · exact (mul_lt_mul_of_pos_left hp.1.2 hρ).trans_le hR
  · change y₀ + ρ • p.2 ∈ Metric.ball (0 : Vec n) S
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖y₀ + ρ • p.2‖ ≤ ‖y₀‖ + ‖ρ • p.2‖ := norm_add_le _ _
      _ = ‖y₀‖ + ρ * ‖p.2‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
      _ < ‖y₀‖ + ρ * R := add_lt_add_right (mul_lt_mul_of_pos_left hp₂ hρ) _
      _ ≤ S := hfit

private theorem tsupport_comp_spineUnscale_subset {n : ℕ} (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (φ : Point n → ℝ) :
    tsupport (φ ∘ spineUnscale y₀ ρ) ⊆ spineRescale y₀ ρ '' tsupport φ := by
  have hpre : tsupport (φ ∘ spineUnscale y₀ ρ) ⊆ spineUnscale y₀ ρ ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport φ).preimage
      (contDiff_spineUnscale y₀ ρ).continuous)
    intro q hq
    exact subset_tsupport φ hq
  intro q hq
  exact ⟨spineUnscale y₀ ρ q, hpre hq, spineRescale_spineUnscale y₀ hρ q⟩

/-- Transport a compactly supported test to a cylinder containing the rescaled support. -/
noncomputable def spineRescaleTest {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    TestFunction (doubledCylinder n S) ℝ ⊤ := by
  let ψ := (φ : Point n → ℝ) ∘ spineUnscale y₀ ρ
  have hψ := tsupport_comp_spineUnscale_subset y₀ hρ.ne' (φ : Point n → ℝ)
  have hT : Continuous (spineRescale y₀ ρ) := by
    unfold spineRescale
    fun_prop
  refine ⟨ψ, φ.contDiff.comp (contDiff_spineUnscale y₀ ρ), ?_, ?_⟩
  · exact (φ.hasCompactSupport.image hT).of_isClosed_subset (isClosed_tsupport ψ) hψ
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hψ hq
    exact mapsTo_spineRescale_doubledCylinder y₀ hρ hfit (φ.tsupport_subset hp)

theorem spineRescaleTest_apply_spineRescale {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) (p : Point n) :
    spineRescaleTest y₀ hρ hfit φ (spineRescale y₀ ρ p) = φ p := by
  change φ (spineUnscale y₀ ρ (spineRescale y₀ ρ p)) = φ p
  rw [spineUnscale_spineRescale y₀ hρ.ne']

theorem spineRescaleTest_even {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    (hEven : ∀ p : Point n, φ (-p.1, p.2) = φ p) :
    ∀ q : Point n, spineRescaleTest y₀ hρ hfit φ (-q.1, q.2) =
      spineRescaleTest y₀ hρ hfit φ q := by
  intro q
  change φ (ρ⁻¹ * (-q.1), ρ⁻¹ • (q.2 - y₀)) = φ (spineUnscale y₀ ρ q)
  rw [mul_neg]
  exact hEven (spineUnscale y₀ ρ q)

/-- On the positive half-space the transformed test is supported in the
image of the positive cylinder, including for purposes of differentiation. -/
theorem notMem_tsupport_spineRescaleTest {n : ℕ} (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    {q : Point n} (hPos : 0 < q.1) (hOut : q ∉ spineRescale y₀ ρ '' cylinder n R) :
    q ∉ tsupport (fun x => spineRescaleTest y₀ hρ hfit φ x) := by
  intro hq
  obtain ⟨p, hp, rfl⟩ := tsupport_comp_spineUnscale_subset y₀ hρ.ne' (φ : Point n → ℝ) hq
  have hpR := φ.tsupport_subset hp
  have hp₀ : 0 < p.1 := (mul_pos_iff_of_pos_left hρ).mp hPos
  exact hOut ⟨p, ⟨⟨hp₀, hpR.1.2⟩, hpR.2⟩, rfl⟩

private theorem dirDeriv_eq_zero_of_notMem_tsupport {n : ℕ} (v : Point n)
    {u : Point n → ℝ} {q : Point n} (hq : q ∉ tsupport u) :
    dirDeriv v u q = 0 := by
  simp only [dirDeriv, fderiv_of_notMem_tsupport ℝ hq, zero_apply]

private theorem dirDeriv_dirDeriv_eq_zero_of_notMem_tsupport {n : ℕ} (v : Point n)
    {u : Point n → ℝ} {q : Point n} (hq : q ∉ tsupport u) :
    dirDeriv v (dirDeriv v u) q = 0 :=
  dirDeriv_eq_zero_of_notMem_tsupport v (fun hv => hq (tsupport_fderiv_apply_subset ℝ v hv))

theorem translationOp_eq_zero_of_notMem_tsupport {n : ℕ} (k : ℕ)
    {u : Point n → ℝ} {q : Point n} (hq : q ∉ tsupport u) :
    translationOp k u q = 0 := by
  simp only [translationOp, dirDeriv_eq_zero_of_notMem_tsupport _ hq,
    dirDeriv_dirDeriv_eq_zero_of_notMem_tsupport _ hq, smul_zero, Finset.sum_const_zero, add_zero]

theorem degreeOneOp_eq_zero_of_notMem_tsupport {n : ℕ} (k : ℕ)
    {u : Point n → ℝ} {q : Point n} (hq : q ∉ tsupport u) :
    degreeOneOp k u q = 0 := by
  simp only [degreeOneOp, dirDeriv_eq_zero_of_notMem_tsupport _ hq,
    dirDeriv_dirDeriv_eq_zero_of_notMem_tsupport _ hq, smul_zero, Finset.sum_const_zero, add_zero]

end Schauder.Analyticity
