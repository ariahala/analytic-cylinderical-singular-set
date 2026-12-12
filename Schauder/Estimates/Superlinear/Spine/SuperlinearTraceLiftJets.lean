import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLifting
import Schauder.Analysis.Holder.CoordinateArrayBounds

/-! Weighted derivative arrays of the smoothed angular trace lifting. -/

namespace Schauder

open Set
open scoped ContDiff NNReal Topology

noncomputable section

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem traceLift_dirDeriv_comp_clm (A : E →L[ℝ] F) (v : Point n)
    {u : Point n → E} {p : Point n} (hu : DifferentiableAt ℝ u p) :
    dirDeriv v (A ∘ u) p = A (dirDeriv v u p) := by
  simp only [dirDeriv, A.fderiv_comp_left hu, ContinuousLinearMap.comp_apply]

private theorem traceLift_dirDeriv_dirDeriv_comp_clm (A : E →L[ℝ] F) (v w : Point n)
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 2 u p) :
    dirDeriv v (dirDeriv w (A ∘ u)) p = A (dirDeriv v (dirDeriv w u) p) := by
  have he : dirDeriv w (A ∘ u) =ᶠ[𝓝 p] A ∘ dirDeriv w u := by
    filter_upwards [hu.eventually (by decide)] with q hq
    exact traceLift_dirDeriv_comp_clm A w (hq.differentiableAt (by decide))
  have hD : DifferentiableAt ℝ (dirDeriv w u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by decide)
  change fderiv ℝ (dirDeriv w (A ∘ u)) p v = _
  rw [he.fderiv_eq]
  exact traceLift_dirDeriv_comp_clm A v hD

private theorem rCylGradient_component (u : Point n → E) (p : Point n) (i : Fin (n + 1)) :
    rCylGradient u p i = p.1 • dirDeriv (coordDir n i) u p := rfl

private theorem rSqCylHessian_component (u : Point n → E) (p : Point n) (i j : Fin (n + 1)) :
    rSqCylHessian u p i j =
      p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u) p := by
  change p.1 • (p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u) p) = _
  rw [smul_smul, pow_two]

private theorem rCylGradient_comp_clm (A : E →L[ℝ] F) {u : Point n → E}
    {p : Point n} (hu : DifferentiableAt ℝ u p) (i : Fin (n + 1)) :
    rCylGradient (A ∘ u) p i = A (rCylGradient u p i) := by
  rw [rCylGradient_component, rCylGradient_component, traceLift_dirDeriv_comp_clm A _ hu,
    map_smul]

private theorem rSqCylHessian_comp_clm (A : E →L[ℝ] F) {u : Point n → E}
    {p : Point n} (hu : ContDiffAt ℝ 2 u p) (i j : Fin (n + 1)) :
    rSqCylHessian (A ∘ u) p i j = A (rSqCylHessian u p i j) := by
  rw [rSqCylHessian_component, rSqCylHessian_component,
    traceLift_dirDeriv_dirDeriv_comp_clm A _ _ hu, map_smul]

/-- The angular square root of the weighted gradient of the trace lift,
expressed using the bounded inverse square root applied to the smoothed trace. -/
def superlinearTraceLiftMixedGradient {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (G : Vec n → CountableAngularModes) (p : Point n) :
    PiLp 2 (fun _ : Fin (n + 1) => CountableAngularModes) :=
  WithLp.toLp 2 fun i =>
    -superlinearAngularInverseSqrt hgap eigen heigen
      (rCylGradient (traceMollify (standardTraceBump n) G) p i)

private theorem sqrt_mul_inv_eq_inv_sqrt {ell : ℝ} (h : 0 < ell) :
    (Real.sqrt ell : ℂ) * (ell : ℂ)⁻¹ = (Real.sqrt ell : ℂ)⁻¹ := by
  have hs : (Real.sqrt ell : ℂ) ^ 2 = (ell : ℂ) := by
    exact_mod_cast Real.sq_sqrt h.le
  have hn : (Real.sqrt ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  rw [← hs]
  field_simp [hn]

/-- The derivatives of the trace lift are images of the smoothed trace
derivatives under the bounded angular inverses. -/
theorem superlinearTraceLift_jet_identities {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) {H α : ℝ≥0} (hα : 0 < α)
    {G : Vec n → CountableAngularModes} (hG : HolderWith H α G) :
    let S := traceMollify (standardTraceBump n) G
    let Ainv := superlinearAngularInverse hgap eigen heigen
    let qLift := fun p => -Ainv (S p)
    (∀ p ∈ cylinder n 1, ∀ i, rCylGradient qLift p i = -Ainv (rCylGradient S p i)) ∧
    (∀ p ∈ cylinder n 1, ∀ i j, rSqCylHessian qLift p i j = -Ainv (rSqCylHessian S p i j)) ∧
    (∀ p ∈ cylinder n 1, ∀ i ℓ,
      superlinearTraceLiftMixedGradient hgap eigen heigen G p i ℓ =
        (Real.sqrt (eigen ℓ) : ℂ) * rCylGradient qLift p i ℓ) := by
  intro S Ainv qLift
  let A : CountableAngularModes →L[ℝ] CountableAngularModes :=
    -(Ainv.restrictScalars ℝ)
  have hqLift : qLift = A ∘ S := rfl
  have hS (p : Point n) (hp : p ∈ cylinder n 1) : ContDiffAt ℝ 2 S p := by
    have hSmooth := traceMollify_contDiffOn (standardTraceBump n) (by norm_num [standardTraceBump])
      (hG.continuous hα)
    have h₂ : ContDiffOn ℝ 2 S (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))) :=
      hSmooth.of_le (by simp)
    exact h₂.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)
  have h₁ (p : Point n) (hp : p ∈ cylinder n 1) (i : Fin (n + 1)) :
      rCylGradient qLift p i = -Ainv (rCylGradient S p i) := by
    rw [hqLift]
    exact rCylGradient_comp_clm A ((hS p hp).differentiableAt (by decide)) i
  refine ⟨h₁, ?_, ?_⟩
  · intro p hp i j
    rw [hqLift]
    exact rSqCylHessian_comp_clm A (hS p hp) i j
  · intro p hp i ℓ
    rw [h₁ p hp i]
    let z := rCylGradient S p i
    change (-superlinearAngularInverseSqrt hgap eigen heigen z) ℓ =
      (Real.sqrt (eigen ℓ) : ℂ) * (-Ainv z) ℓ
    simp only [Ainv, lp.coeFn_neg, Pi.neg_apply, superlinearAngularInverseSqrt_apply,
      superlinearAngularInverse_apply, mul_neg, ← mul_assoc,
      sqrt_mul_inv_eq_inv_sqrt (hgap.trans_le (heigen ℓ))]

private theorem norm_neg_clm_apply_le_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Z →L[ℂ] Z) {D a t : ℝ} (hD : 0 ≤ D) (hA : ‖A‖ ≤ D) {x : Z}
    (hx : ‖x‖ ≤ a * t) : ‖-A x‖ ≤ (D * a) * t := by
  rw [norm_neg, mul_assoc]
  exact ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))).trans
    (mul_le_mul_of_nonneg_left hx hD)

private theorem norm_piLp_two_le_sum_mul {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
    (x : PiLp 2 (fun _ : ι => Z)) (a : ι → ℝ) (t : ℝ)
    (h : ∀ i, ‖x i‖ ≤ a i * t) : ‖x‖ ≤ (∑ i, a i) * t := by
  refine (norm_piLp_two_le_sum x).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i

private theorem norm_traceLift_jet_sum_le {m : ℕ}
    {A B : CountableAngularModes →L[ℂ] CountableAngularModes} {D₁ D₂ t : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hA : ‖A‖ ≤ D₁) (hB : ‖B‖ ≤ D₂)
    (a : Fin m → ℝ) (b : Fin m → Fin m → ℝ)
    {J₁ : Fin m → CountableAngularModes} {J₂ : Fin m → Fin m → CountableAngularModes}
    {U V : PiLp 2 (fun _ : Fin m => CountableAngularModes)}
    {W : PiLp 2 (fun _ : Fin m => PiLp 2 (fun _ : Fin m => CountableAngularModes))}
    (hJ₁ : ∀ i, ‖J₁ i‖ ≤ a i * t) (hJ₂ : ∀ i j, ‖J₂ i j‖ ≤ b i j * t)
    (hU : ∀ i, U i = -A (J₁ i)) (hV : ∀ i, V i = -B (J₁ i))
    (hW : ∀ i j, W i j = -A (J₂ i j)) :
    ‖U‖ + ‖V‖ + ‖W‖ ≤
      ((∑ i, D₁ * a i) + (∑ i, D₂ * a i) + ∑ i, ∑ j, D₁ * b i j) * t := by
  have h₁ : ‖U‖ ≤ (∑ i, D₁ * a i) * t := by
    apply norm_piLp_two_le_sum_mul
    intro i
    rw [hU]
    exact norm_neg_clm_apply_le_mul A hD₁ hA (hJ₁ i)
  have h₂ : ‖V‖ ≤ (∑ i, D₂ * a i) * t := by
    apply norm_piLp_two_le_sum_mul
    intro i
    rw [hV]
    exact norm_neg_clm_apply_le_mul B hD₂ hB (hJ₁ i)
  have h₃ : ‖W‖ ≤ (∑ i, ∑ j, D₁ * b i j) * t := by
    apply norm_piLp_two_le_sum_mul
    intro i
    apply norm_piLp_two_le_sum_mul
    intro j
    rw [hW]
    exact norm_neg_clm_apply_le_mul A hD₁ hA (hJ₂ i j)
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add h₁ h₂) h₃

private theorem neg_clm_apply_sub {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Z →L[ℂ] Z) (z w : Z) :
    -A z - -A w = -A (z - w) := by
  simp only [map_sub, neg_sub_neg, neg_sub]

/-- The weighted first derivatives, mixed angular first derivatives, and
weighted second derivatives of the trace lift have a common decay and
joint Hölder bound. The constant depends on the dimension and the spectral gap. -/
theorem exists_superlinearTraceLift_weighted_jet_bounds (n : ℕ) {gap : ℝ} (hgap : 0 < gap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
        {H α : ℝ≥0} (_hα : 0 < α) {G : Vec n → CountableAngularModes},
      HolderWith H α G →
      let S := traceMollify (standardTraceBump n) G
      let Ainv := superlinearAngularInverse hgap eigen heigen
      let qLift := fun p => -Ainv (S p)
      let mixed := superlinearTraceLiftMixedGradient hgap eigen heigen G
      (∀ p ∈ cylinder n 1,
        ‖rCylGradient qLift p‖ + ‖mixed p‖ + ‖rSqCylHessian qLift p‖ ≤
          C * H * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
        ‖rCylGradient qLift p - rCylGradient qLift q‖ +
          ‖mixed p - mixed q‖ + ‖rSqCylHessian qLift p - rSqCylHessian qLift q‖ ≤
          C * H * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨a, b, hjet⟩ := exists_traceMollify_weighted_coordinate_bounds n
  let D₁ := gap⁻¹
  let D₂ := (Real.sqrt gap)⁻¹
  let C := (∑ i, D₁ * (a i : ℝ)) + (∑ i, D₂ * (a i : ℝ)) + ∑ i, ∑ j, D₁ * (b i j : ℝ)
  have hD₁ : 0 ≤ D₁ := inv_nonneg.mpr hgap.le
  have hD₂ : 0 ≤ D₂ := inv_nonneg.mpr (Real.sqrt_nonneg gap)
  have hC : 0 ≤ C :=
    add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg hD₁ (a i).coe_nonneg)
      (Finset.sum_nonneg fun i _ => mul_nonneg hD₂ (a i).coe_nonneg))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg hD₁ (b i j).coe_nonneg)
  refine ⟨C, hC, ?_⟩
  intro eigen heigen H α hα G hG S Ainv qLift mixed
  let Asqrt := superlinearAngularInverseSqrt hgap eigen heigen
  have hAinv : ‖Ainv‖ ≤ D₁ := norm_superlinearAngularInverse_le hgap eigen heigen
  have hAsqrt : ‖Asqrt‖ ≤ D₂ := norm_superlinearAngularInverseSqrt_le hgap eigen heigen
  obtain ⟨h₁, h₂, _⟩ := superlinearTraceLift_jet_identities hgap eigen heigen hα hG
  obtain ⟨hJ₁, hJ₁diff, hJ₂, hJ₂diff⟩ := hjet hα hG
  have hmixed (p : Point n) (i : Fin (n + 1)) :
      mixed p i = -Asqrt (rCylGradient S p i) := rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [mul_assoc]
    exact norm_traceLift_jet_sum_le hD₁ hD₂ hAinv hAsqrt (fun i => a i) (fun i j => b i j)
      (J₁ := fun i => rCylGradient S p i) (J₂ := fun i j => rSqCylHessian S p i j)
      (fun i => by simpa only [rCylGradient_component] using hJ₁ i p hp)
      (fun i j => by simpa only [rSqCylHessian_component] using hJ₂ i j p hp)
      (h₁ p hp) (hmixed p) (h₂ p hp)
  · intro p hp q hq
    rw [mul_assoc]
    refine norm_traceLift_jet_sum_le hD₁ hD₂ hAinv hAsqrt (fun i => a i) (fun i j => b i j)
      (J₁ := fun i => rCylGradient S p i - rCylGradient S q i)
      (J₂ := fun i j => rSqCylHessian S p i j - rSqCylHessian S q i j)
      (fun i => by simpa only [rCylGradient_component] using hJ₁diff i p q hp hq)
      (fun i j => by simpa only [rSqCylHessian_component] using hJ₂diff i j p q hp hq)
      ?_ ?_ ?_
    · intro i
      change rCylGradient qLift p i - rCylGradient qLift q i = _
      rw [h₁ p hp i, h₁ q hq i, neg_clm_apply_sub]
    · intro i
      change mixed p i - mixed q i = _
      rw [hmixed p i, hmixed q i, neg_clm_apply_sub]
    · intro i j
      change rSqCylHessian qLift p i j - rSqCylHessian qLift q i j = _
      rw [h₂ p hp i j, h₂ q hq i j, neg_clm_apply_sub]

end

end Schauder
