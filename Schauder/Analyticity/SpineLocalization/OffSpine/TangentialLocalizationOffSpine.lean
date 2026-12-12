import Schauder.Estimates.Exceptional.ExceptionalAnnularEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralInterior
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineCoefficients
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescale
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescaledData

/-!
# The superlinear equation on off-spine balls

The base dilation can be much smaller than the center radius. The ratio of
these two scales enters the angular spectrum and the forcing quadratically.
-/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped ContDiff Laplacian NNReal RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The off-spine change of variables, with the factor `(ρ / r₀)²`
placed in the angular operator. -/
theorem superlinear_offSpine_rescaled_equation [FiniteDimensional ℝ V]
    {q f Aq : V → E} {p x e : V} {k ρ : ℝ}
    (h₀ : 0 < superlinearRadius e p) (hr : 0 < superlinearRadius e (p + ρ • x))
    (hq : DifferentiableAt ℝ q (p + ρ • x))
    (heq : let y := p + ρ • x
      superlinearRadius e y ^ 2 • Δ q y +
        fderiv ℝ q y (((k + 1) * superlinearRadius e y) • e) = f y + Aq y) :
    let y := p + ρ • x
    let r := superlinearRadius e y
    let r₀ := superlinearRadius e p
    let u := fun z => q (p + ρ • z)
    Δ u x + (((k + 1) * ρ) / r) • fderiv ℝ u x e -
      (r₀ / r) ^ 2 • ((ρ / r₀) ^ 2 • Aq y) = (ρ / r) ^ 2 • f y := by
  intro y r r₀ u
  have hr' : r ≠ 0 := hr.ne'
  have h₀' : r₀ ≠ 0 := h₀.ne'
  have hΔ : Δ u x = ρ ^ 2 • Δ q y := by
    have h : u = fun z => (fun t => q (t + p)) (ρ • z) := by
      funext z
      change q (p + ρ • z) = q (ρ • z + p)
      rw [add_comm]
    rw [h]
    calc
      _ = ρ ^ 2 • Δ (fun t => q (t + p)) (ρ • x) :=
        congrFun (laplacian_comp_smul_right ρ (fun t => q (t + p))) x
      _ = _ := by
        rw [laplacian_comp_add_right]
        change ρ ^ 2 • Δ q (ρ • x + p) = _
        rw [add_comm]
  have hD : fderiv ℝ u x e = ρ • fderiv ℝ q y e := fderiv_spine_rescale_apply hq e
  have hAngular : (r₀ / r) ^ 2 * (ρ / r₀) ^ 2 = (ρ / r) ^ 2 := by
    field_simp [hr', h₀']
  have hLaplace : (ρ / r) ^ 2 * r ^ 2 = ρ ^ 2 := by
    field_simp [hr']
  have hDrift : (ρ / r) ^ 2 * ((k + 1) * r) = (((k + 1) * ρ) / r) * ρ := by
    field_simp [hr']
  change r ^ 2 • Δ q y + fderiv ℝ q y (((k + 1) * r) • e) = f y + Aq y at heq
  have hSource : r ^ 2 • Δ q y + ((k + 1) * r) • fderiv ℝ q y e - Aq y = f y := by
    have hLinear : fderiv ℝ q y (((k + 1) * r) • e) =
        ((k + 1) * r) • fderiv ℝ q y e := map_smul _ _ _
    rw [← hLinear, heq, add_sub_cancel_right]
  calc
    _ = ρ ^ 2 • Δ q y + ((((k + 1) * ρ) / r) * ρ) • fderiv ℝ q y e -
        (ρ / r) ^ 2 • Aq y := by
      simp only [hΔ, hD, smul_smul, hAngular]
    _ = (ρ / r) ^ 2 • (r ^ 2 • Δ q y + ((k + 1) * r) • fderiv ℝ q y e - Aq y) := by
      simp only [smul_sub, smul_add, smul_smul, hLaplace, hDrift]
    _ = _ := by rw [hSource]

/-- Scaling the angular image by `ratio²` replaces its spectral sequence by
`ratio² * eigen`. Nonnegativity of the new sequence follows from that of the old one. -/
theorem superlinearAngularImage_smul_sq (ratio : ℝ) (eigen : ℕ → ℝ)
    {q Aq : CountableAngularModes} (h : ∀ i, Aq i = (eigen i : ℂ) * q i) (i : ℕ) :
    (ratio ^ 2 • Aq) i = ((ratio ^ 2 * eigen i : ℝ) : ℂ) * q i := by
  simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, h, Complex.ofReal_mul, mul_assoc]

/-- The normalized equation has uniformly positive angular coefficient and
bounded Lipschitz and Hölder coefficients, even when the ratio `ratio` vanishes. -/
theorem superlinear_offSpine_coefficient_bounds {e : V} (he : ‖e‖ = 1)
    (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) {ratio : ℝ} (hRatio : 0 ≤ ratio) (hRatio₁ : ratio ≤ 1) :
    let S := ball (0 : V) (1 / 8)
    let r := fun x => 1 + superlinearRadius e (ratio • x)
    let a := fun x => (r x ^ 2)⁻¹
    let b := fun x => ratio * (((k : ℝ) + 1) / r x)
    (∀ x ∈ S, 0 < r x) ∧ (∀ x ∈ S, (1 / 2 : ℝ) ≤ a x) ∧
      LipschitzOnWith 8 a S ∧ HolderBoundOn α S a 8 ∧
      HolderBoundOn α S b (2 * (k + 1)) := by
  intro S r a b
  have hmap : MapsTo (fun x : V => ratio • x) S S := by
    intro x hx
    change ratio • x ∈ ball (0 : V) (1 / 8)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hRatio]
    exact (mul_le_of_le_one_left (norm_nonneg x) hRatio₁).trans_lt (mem_ball_zero_iff.mp hx)
  have hdist (x y : V) : dist (ratio • x) (ratio • y) ≤ dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg hRatio]
    exact mul_le_of_le_one_left dist_nonneg hRatio₁
  have hp (x : V) (hx : x ∈ S) : 0 < r x := by
    have habs : |superlinearRadius e (ratio • x)| ≤ ‖ratio • x‖ := by
      simpa only [superlinearRadius, he, one_mul] using abs_real_inner_le_norm e (ratio • x)
    have hnorm : ‖ratio • x‖ < (1 / 8 : ℝ) := mem_ball_zero_iff.mp (hmap hx)
    change 0 < 1 + superlinearRadius e (ratio • x)
    linarith only [(abs_le.mp habs).1, hnorm]
  have compHolder {g : V → ℝ} {M : ℝ≥0} (h : HolderBoundOn α S g M) :
      HolderBoundOn α S (fun x => g (ratio • x)) M :=
    ⟨fun x hx => h.norm_le _ (hmap hx), HolderOnWith.of_dist_le fun x hx y hy =>
      (h.holder.dist_le (hmap hx) (hmap hy)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg)
          M.coe_nonneg)⟩
  obtain ⟨hpos, hLip, ha, hb⟩ := superlinear_spine_coefficient_bounds he k hα
  have hb₀ : HolderBoundOn α S (fun x => ((k : ℝ) + 1) / r x) (2 * (k + 1)) :=
    compHolder hb
  have hRationorm : ‖ratio‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (show ‖ratio‖ ≤ 1 from (Real.norm_of_nonneg hRatio).trans_le hRatio₁)
  refine ⟨hp, fun x hx => hpos _ (hmap hx), ?_, compHolder ha, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    exact (hLip.dist_le_mul _ (hmap hx) _ (hmap hy)).trans
      (mul_le_mul_of_nonneg_left (hdist x y) (by norm_num))
  · have h := (hb₀.const_smul ratio).mono
      (mul_le_of_le_one_left (zero_le : 0 ≤ (2 * (k + 1) : ℝ≥0)) hRationorm)
    simpa only [b, smul_eq_mul] using h

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Uniform spectral interior estimates on a ball whose size is small
relative to its distance from the spine. The rescaled forcing gains the
square of the ratio of these scales, and the same ratio scales the
spectrum in the five estimated outputs. -/
theorem exists_uniform_superlinear_offSpine_interior_estimate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let v := e i₀
    let S := ball (0 : V) (1 / 8)
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ (p : V) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius v p →
        ∀ {q Aq f : V → CountableAngularModes} {M G : ℝ≥0},
          let T := fun x : V => p + ρ • x
          let U := ball p (ρ * (1 / 8))
          let ratio : ℝ≥0 := (ρ / superlinearRadius v p).toNNReal
          ContDiffOn ℝ 2 q U →
          (∀ x ∈ U, ‖q x‖ ≤ M) →
          HolderBoundOn α S (fun x => f (T x)) G →
          (∀ x ∈ U, ∀ i, Aq x i = (eigen i : ℂ) * q x i) →
          (∀ x ∈ U, superlinearRadius v x ^ 2 • Δ q x +
            fderiv ℝ q x ((((k : ℝ) + 1) * superlinearRadius v x) • v) = f x + Aq x) →
          ∀ j, ∃ F : ball (0 : V) (1 / 16) → CountableAngularModes,
            (∀ x i, F x i =
              superlinearSpectralTerm (terms j) (fun i => (ratio : ℝ) ^ 2 * eigen i) (q ∘ T) x i) ∧
            (∀ x, ‖F x‖ ≤ (C * (M + ratio ^ 2 * G) : ℝ≥0)) ∧
            HolderWith (C * (M + ratio ^ 2 * G)) α F := by
  intro v S
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_spectral_interior_estimate
    φ hα₀ hα₁ e i₀ terms (aMin := 1 / 2) (by norm_num) 8 (2 * (k + 1))
    (r := 1 / 16) (R := 1 / 8) 0 0 (by norm_num) (by norm_num)
  refine ⟨16 * C, ?_⟩
  intro eigen heigen p ρ hρ hρp q Aq f M G T U ratio hq hM hf hGraph hEq j
  let r₀ := superlinearRadius v p
  have hr₀ : 0 < r₀ := hρ.trans_le hρp
  have hRatio : (ratio : ℝ) = ρ / r₀ := Real.coe_toNNReal _ (div_nonneg hρ.le hr₀.le)
  have hRatio₁ : (ratio : ℝ) ≤ 1 := by rw [hRatio]; exact (div_le_one₀ hr₀).mpr hρp
  let r (x : V) := 1 + superlinearRadius v ((ratio : ℝ) • x)
  let a (x : V) := (r x ^ 2)⁻¹
  let b (x : V) := (ratio : ℝ) * (((k : ℝ) + 1) / r x)
  let u := q ∘ T
  let A (x : V) := (ratio : ℝ) ^ 2 • Aq (T x)
  let g (x : V) := (ratio : ℝ) ^ 2 • (a x • f (T x))
  let eigenScaled (i : ℕ) := (ratio : ℝ) ^ 2 * eigen i
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  obtain ⟨hpos, ha₀, hLip, ha, hb⟩ :=
    superlinear_offSpine_coefficient_bounds hv k hα₁.le ratio.coe_nonneg hRatio₁
  have hmap : MapsTo T S U := mapsTo_exceptional_rescale_ball p hρ (1 / 8)
  have hT : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul ρ)
  have huc : ContDiffOn ℝ 2 u S := hq.comp hT.contDiffOn hmap
  have huM : ∀ x ∈ S, ‖u x‖ ≤ M := fun x hx => hM _ (hmap hx)
  have hNorm : ‖(ratio : ℝ) ^ 2‖₊ = ratio ^ 2 := by
    apply NNReal.eq
    rw [coe_nnNorm, NNReal.coe_pow, Real.norm_of_nonneg (sq_nonneg _)]
  have hSource : HolderBoundOn α S g (16 * (ratio ^ 2 * G)) := by
    have h := (ha.smul hf).const_smul ((ratio : ℝ) ^ 2)
    change HolderBoundOn α S g (‖(ratio : ℝ) ^ 2‖₊ * (2 * 8 * G)) at h
    rw [hNorm, show ratio ^ 2 * (2 * 8 * G) = 16 * (ratio ^ 2 * G) by ring] at h
    exact h
  have hEigenScaled (i : ℕ) : 0 ≤ eigenScaled i := mul_nonneg (sq_nonneg _) (heigen i)
  have hGraph' (x : V) (hx : x ∈ S) (i : ℕ) : A x i = (eigenScaled i : ℂ) * u x i :=
    superlinearAngularImage_smul_sq (ratio : ℝ) eigen (hGraph _ (hmap hx)) i
  have hRadius (x : V) : superlinearRadius v (T x) = r₀ * r x := by
    change superlinearRadius v (p + ρ • x) = _
    rw [superlinearRadius_rescale]
    change r₀ + ρ * superlinearRadius v x = r₀ * (1 + superlinearRadius v ((ratio : ℝ) • x))
    simp only [superlinearRadius, real_inner_smul_right, hRatio]
    field_simp [hr₀.ne']
  have hEq' (x : V) (hx : x ∈ S) :
      Δ u x + b x • fderiv ℝ u x (e i₀) - a x • A x = g x := by
    have hrx : 0 < r x := hpos x hx
    have hr : 0 < superlinearRadius v (T x) := by
      rw [hRadius]
      exact mul_pos hr₀ hrx
    have hAngular : (r₀ / superlinearRadius v (T x)) ^ 2 = a x := by
      change (r₀ / superlinearRadius v (T x)) ^ 2 = (r x ^ 2)⁻¹
      rw [hRadius, div_mul_cancel_left₀ hr₀.ne', inv_pow]
    have hDrift : (((k : ℝ) + 1) * ρ) / superlinearRadius v (T x) = b x := by
      rw [hRadius]
      change ((k + 1) * ρ) / (r₀ * r x) = (ratio : ℝ) * ((k + 1) / r x)
      rw [hRatio, mul_comm ((k : ℝ) + 1) ρ, mul_div_mul_comm]
    have hForcing : (ρ / superlinearRadius v (T x)) ^ 2 = (ratio : ℝ) ^ 2 * a x := by
      rw [hRadius, hRatio]
      change (ρ / (r₀ * r x)) ^ 2 = (ρ / r₀) ^ 2 * (r x ^ 2)⁻¹
      rw [← div_div, div_eq_mul_inv (ρ / r₀), mul_pow, inv_pow]
    have hqAt := hq.contDiffAt (isOpen_ball.mem_nhds (hmap hx))
    have heq := superlinear_offSpine_rescaled_equation hr₀ hr
      (hqAt.differentiableAt (by norm_num)) (hEq _ (hmap hx))
    change Δ u x + (((k : ℝ) + 1) * ρ / superlinearRadius v (T x)) •
        fderiv ℝ u x v - (r₀ / superlinearRadius v (T x)) ^ 2 •
          ((ρ / r₀) ^ 2 • Aq (T x)) = (ρ / superlinearRadius v (T x)) ^ 2 • f (T x) at heq
    rw [hDrift, hAngular, hForcing, ← hRatio, ← smul_smul ((ratio : ℝ) ^ 2) (a x)] at heq
    exact heq
  obtain ⟨F, hF, hSize, hHolder⟩ :=
    hC eigenScaled hEigenScaled ha₀ hLip hb huc huM hSource hGraph' hEq' j
  have hBound : C * (M + 16 * (ratio ^ 2 * G)) ≤ 16 * C * (M + ratio ^ 2 * G) := by
    calc
      _ ≤ C * (16 * M + 16 * (ratio ^ 2 * G)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) le_rfl) zero_le
      _ = _ := by ring
  exact ⟨F, hF, fun x => (hSize x).trans (by exact_mod_cast hBound), HolderWith.mono hHolder hBound⟩

end Schauder.Analyticity
