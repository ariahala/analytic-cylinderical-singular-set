import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonReconstruction
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionLocal

/-! # Weighted base derivatives on the normalized annulus

On the ball of radius `1/8` about `(1,0)`, radial powers and the inverse radius
are smooth multipliers. The constants in the two-point estimates below are
uniform in the Hölder exponent, the slice field and its comparison amplitude.
-/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

noncomputable section

open private exists_finite_jet_envelope from
  Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "𝔹(" n ")" => ball ((1, 0) : Point n) (1 / 8)

/-- The closed ball used for the weighted base jets lies in the normalized comparison annulus. -/
theorem closedBall_subset_unitAnnulusNormalizedBase (n : ℕ) :
    closedBall ((1, 0) : Point n) (1 / 8) ⊆ unitAnnulusNormalizedBase n := by
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc]
  intro x hx
  exact ⟨⟨lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 1 - 1 / 8) hx.1.1,
    lt_of_le_of_lt hx.1.2 (by norm_num : (1 + 1 / 8 : ℝ) < 3 / 2)⟩,
    lt_of_le_of_lt hx.2 (by norm_num : (1 / 8 : ℝ) < 1 / 2)⟩

private theorem normalizedBase_open (n : ℕ) : IsOpen (unitAnnulusNormalizedBase n) :=
  isOpen_Ioo.prod isOpen_ball

private theorem exists_ball_holder_of_smooth_weight {n : ℕ} (j : ℕ) {w : Point n → E}
    (hw : ContDiffOn ℝ ∞ w (unitAnnulusNormalizedBase n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → HorizontalHolderBound 𝔹(n) w j α M := by
  have hsub := closedBall_subset_unitAnnulusNormalizedBase n
  obtain ⟨L, hL, hjet⟩ := exists_finite_jet_envelope (isCompact_closedBall _ _) hsub
    (normalizedBase_open n) hw (j + 1)
  exact ⟨2 * L, by positivity, fun hα hα₁ ↦ horizontalHolderBound_of_succ (convex_ball _ _)
    (fun x hx ↦ hw.contDiffAt ((normalizedBase_open n).mem_nhds (hsub (ball_subset_closedBall hx))))
    hL hα hα₁ (fun i hi x hx ↦ hjet i hi x (ball_subset_closedBall hx))⟩

private theorem holder_jet_on_ball {n j N : ℕ} {u : Point n → E} {α D : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hD : 0 ≤ D)
    (hu : ContDiffOn ℝ ∞ u (unitAnnulusNormalizedBase n)) (hj : j ≤ N)
    (h : HorizontalHolderBound (unitAnnulusNormalizedBase n) u N α D) :
    HorizontalHolderBound 𝔹(n) u j α (2 * D) := by
  have hsub := ball_subset_closedBall.trans (closedBall_subset_unitAnnulusNormalizedBase n)
  refine ⟨fun i hi x hx ↦ (h.1 i (hi.trans hj) x (hsub hx)).trans (by linarith), ?_⟩
  intro x hx y hy
  exact h.jet_sub_le ((convex_Ioo _ _).prod (convex_ball _ _))
    (fun z hz ↦ (hu.contDiffAt ((normalizedBase_open n).mem_nhds hz)).of_le (by simp))
    hD hα hα₁ hj (hsub hx) (hsub hy)

private theorem exists_radialPower_jet_bound (n j p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Point n → E} {α D : ℝ}, 0 ≤ α → α ≤ 1 → 0 ≤ D →
      HorizontalHolderBound 𝔹(n) u j α D →
      let T := fun x : Point n ↦ x.1 ^ p • iteratedFDeriv ℝ j u x
      (∀ x ∈ 𝔹(n), ‖T x‖ ≤ K * D) ∧
      (∀ x ∈ 𝔹(n), ∀ y ∈ 𝔹(n), ‖T x - T y‖ ≤ K * D * dist x y ^ α) := by
  let w (x : Point n) := x.1 ^ p
  obtain ⟨M, hM, hm⟩ := exists_ball_holder_of_smooth_weight (n := n) 0 (w := w)
    (contDiff_fst.pow p).contDiffOn
  refine ⟨2 * M, by positivity, ?_⟩
  intro u α D hα hα₁ hD hu
  have hw := hm hα hα₁
  have hval (x : Point n) (hx : x ∈ 𝔹(n)) : ‖w x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using hw.1 0 le_rfl x hx
  let J := iteratedFDeriv ℝ j u
  change (∀ x ∈ 𝔹(n), ‖w x • J x‖ ≤ _) ∧ _
  constructor
  · intro x hx
    rw [norm_smul]
    exact mul_le_mul ((hval x hx).trans (by linarith)) (hu.1 j le_rfl x hx)
      (norm_nonneg _) (by positivity)
  · intro x hx y hy
    have hd : ‖w x - w y‖ ≤ M * dist x y ^ α := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map] using hw.2 x hx y hy
    have he : w x • J x - w y • J y = (w x - w y) • J x + w y • (J x - J y) := by
      rw [sub_smul, smul_sub]
      abel
    change ‖w x • J x - w y • J y‖ ≤ _
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul]
    apply (add_le_add
      (mul_le_mul hd (hu.1 j le_rfl x hx) (norm_nonneg _) (by positivity))
      (mul_le_mul (hval y hy) (hu.2 x hx y hy) (norm_nonneg _) hM)).trans_eq
    ring

/-- Multiplying a base derivative by a radial power preserves the comparison
amplitude in both the supremum and the two-point Hölder estimate. -/
theorem exists_normalizedBase_weightedJetBound (n j p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Point n → E} {α D : ℝ} {N : ℕ},
      0 ≤ α → α ≤ 1 → 0 ≤ D → ContDiffOn ℝ ∞ u (unitAnnulusNormalizedBase n) → j ≤ N →
      HorizontalHolderBound (unitAnnulusNormalizedBase n) u N α D →
      let T := fun x : Point n ↦ x.1 ^ p • iteratedFDeriv ℝ j u x
      (∀ x ∈ 𝔹(n), ‖T x‖ ≤ K * D) ∧
      (∀ x ∈ 𝔹(n), ∀ y ∈ 𝔹(n), ‖T x - T y‖ ≤ K * D * dist x y ^ α) := by
  obtain ⟨K, hK, hk⟩ := exists_radialPower_jet_bound (E := E) n j p
  refine ⟨K * 2, by positivity, ?_⟩
  intro u α D N hα hα₁ hD hu hj h
  simpa only [mul_assoc] using hk hα hα₁ (mul_nonneg (by norm_num) hD)
    (holder_jet_on_ball hα hα₁ hD hu hj h)

/-- For the normalized height the inverse radius multiplies the field before
differentiation. All its derivatives are uniformly bounded on the fixed ball. -/
theorem exists_normalizedBase_weightedHeightJetBound (n j p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : Point n → E} {α D : ℝ} {N : ℕ},
      0 ≤ α → α ≤ 1 → 0 ≤ D → ContDiffOn ℝ ∞ u (unitAnnulusNormalizedBase n) → j ≤ N →
      HorizontalHolderBound (unitAnnulusNormalizedBase n) u N α D →
      let T := fun x : Point n ↦ x.1 ^ p • iteratedFDeriv ℝ j (fun z : Point n ↦ z.1⁻¹ • u z) x
      (∀ x ∈ 𝔹(n), ‖T x‖ ≤ K * D) ∧
      (∀ x ∈ 𝔹(n), ∀ y ∈ 𝔹(n), ‖T x - T y‖ ≤ K * D * dist x y ^ α) := by
  let A (z : Point n) := z.1⁻¹ • ContinuousLinearMap.id ℝ E
  have hpos (z : Point n) (hz : z ∈ unitAnnulusNormalizedBase n) : z.1 ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hz.1.1)
  have hA : ContDiffOn ℝ ∞ A (unitAnnulusNormalizedBase n) :=
    (contDiffOn_fst.inv hpos).smul contDiffOn_const
  obtain ⟨M, hM, hm⟩ := exists_ball_holder_of_smooth_weight j hA
  obtain ⟨K, hK, hk⟩ := exists_radialPower_jet_bound (E := E) n j p
  refine ⟨K * (4 * 2 ^ j * M) * 2, by positivity, ?_⟩
  intro u α D N hα hα₁ hD hu hj h
  have hsub := ball_subset_closedBall.trans (closedBall_subset_unitAnnulusNormalizedBase n)
  have hnh (z : Point n) (hz : z ∈ 𝔹(n)) := (normalizedBase_open n).mem_nhds (hsub hz)
  have hdiv := (hm hα hα₁).clm_apply (holder_jet_on_ball hα hα₁ hD hu hj h)
    (convex_ball _ _) hM (mul_nonneg (by norm_num) hD) hα hα₁
    (fun z hz ↦ (hA.contDiffAt (hnh z hz)).of_le (by simp))
    (fun z hz ↦ (hu.contDiffAt (hnh z hz)).of_le (by simp))
  simpa only [A, smul_apply, ContinuousLinearMap.id_apply, mul_assoc] using
    hk hα hα₁ (by positivity) hdiv

end

end Schauder.Analyticity
