import Schauder.Basic

namespace Schauder

open Filter
open scoped BigOperators Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lifting obtained by multiplying the smoothed trace by `r / (k - 1)`. -/
def traceLift (k : ℕ) (S : Point n → E) (p : Point n) : E :=
  ((k : ℝ) - 1)⁻¹ • (p.1 • S p)

/-- The product of a function with the radial coordinate. -/
def radialProduct (V : Point n → E) (p : Point n) : E :=
  p.1 • V p

private theorem dirDeriv_const_smul_local {S : Point n → E} {p : Point n}
    (v : Point n) (c : ℝ) (h : DifferentiableAt ℝ S p) :
    dirDeriv v (fun q => c • S q) p = c • dirDeriv v S p := by
  simp only [dirDeriv, fderiv_fun_const_smul h c, smul_apply]

private theorem dirDeriv_fst_smul {S : Point n → E} {p : Point n}
    (v : Point n) (h : DifferentiableAt ℝ S p) :
    dirDeriv v (fun q => q.1 • S q) p = v.1 • S p + p.1 • dirDeriv v S p := by
  have hf : DifferentiableAt ℝ (fun q : Point n => q.1) p := differentiableAt_fst
  simp [dirDeriv, fderiv_fun_smul hf h, fderiv_fst, add_comm]

/-- The first directional derivative of the trace lifting. -/
theorem dirDeriv_traceLift (k : ℕ) (S : Point n → E) (p v : Point n)
    (h : DifferentiableAt ℝ S p) :
    dirDeriv v (traceLift k S) p =
      ((k : ℝ) - 1)⁻¹ • (v.1 • S p + p.1 • dirDeriv v S p) := by
  have hf : DifferentiableAt ℝ (fun q : Point n => q.1 • S q) p :=
    differentiableAt_fst.smul h
  unfold traceLift
  rw [dirDeriv_const_smul_local v _ hf, dirDeriv_fst_smul v h]

/-- The radial derivative of the trace lifting. -/
theorem traceLift_radial (k : ℕ) (S : Point n → E) (p : Point n)
    (h : DifferentiableAt ℝ S p) :
    dirDeriv (radialDir n) (traceLift k S) p =
      ((k : ℝ) - 1)⁻¹ • (S p + p.1 • dirDeriv (radialDir n) S p) := by
  simpa only [radialDir, one_smul] using dirDeriv_traceLift k S p (radialDir n) h

/-- The derivative of the trace lifting in a tangential coordinate direction. -/
theorem traceLift_tangent (k : ℕ) (S : Point n → E) (p : Point n) (i : Fin n)
    (h : DifferentiableAt ℝ S p) :
    dirDeriv (tangentDir i) (traceLift k S) p =
      ((k : ℝ) - 1)⁻¹ • (p.1 • dirDeriv (tangentDir i) S p) := by
  simpa only [tangentDir, zero_smul, zero_add] using
    dirDeriv_traceLift k S p (tangentDir i) h

/-- The two-direction product rule for the trace lifting. -/
theorem dirDeriv_traceLift_twice (k : ℕ) (S : Point n → E) (p u v : Point n)
    (h : ContDiffAt ℝ 2 S p) :
    dirDeriv u (dirDeriv v (traceLift k S)) p =
      ((k : ℝ) - 1)⁻¹ •
        (v.1 • dirDeriv u S p +
          (u.1 • dirDeriv v S p + p.1 • dirDeriv u (dirDeriv v S) p)) := by
  let F : Point n → E := fun q =>
    ((k : ℝ) - 1)⁻¹ • (v.1 • S q + q.1 • dirDeriv v S q)
  have hnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 S q := h.eventually (by decide)
  have he : dirDeriv v (traceLift k S) =ᶠ[𝓝 p] F := by
    filter_upwards [hnear] with q hq
    exact dirDeriv_traceLift k S q v (hq.differentiableAt (by decide))
  have hS : DifferentiableAt ℝ S p := h.differentiableAt (by decide)
  have hD : DifferentiableAt ℝ (dirDeriv v S) p := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ S) p :=
      ContDiffAt.fderiv_right (m := 1) h (by norm_num)
    have hv : ContDiffAt ℝ 1 (fun q : Point n => fderiv ℝ S q v) p :=
      hf.clm_apply contDiffAt_const
    exact hv.differentiableAt (by decide)
  have h₁ : DifferentiableAt ℝ (fun q => v.1 • S q) p := hS.const_smul _
  have h₂ : DifferentiableAt ℝ (fun q => q.1 • dirDeriv v S q) p :=
    differentiableAt_fst.smul hD
  have hadd :
      dirDeriv u (fun q => v.1 • S q + q.1 • dirDeriv v S q) p =
        dirDeriv u (fun q => v.1 • S q) p +
          dirDeriv u (fun q => q.1 • dirDeriv v S q) p := by
    have hf :
        fderiv ℝ (fun q => v.1 • S q + q.1 • dirDeriv v S q) p =
          fderiv ℝ (fun q => v.1 • S q) p +
            fderiv ℝ (fun q => q.1 • dirDeriv v S q) p :=
      (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
    simpa only [dirDeriv, add_apply] using congrArg (fun L : Point n →L[ℝ] E => L u) hf
  calc
    dirDeriv u (dirDeriv v (traceLift k S)) p = dirDeriv u F p := by
      have hf : fderiv ℝ (dirDeriv v (traceLift k S)) p = fderiv ℝ F p :=
        he.fderiv_eq
      exact congrArg (fun L : Point n →L[ℝ] E => L u) hf
    _ = _ := by
      have hsum : DifferentiableAt ℝ (fun q => v.1 • S q + q.1 • dirDeriv v S q) p :=
        h₁.add h₂
      dsimp only [F]
      rw [dirDeriv_const_smul_local u _ hsum, hadd,
        dirDeriv_const_smul_local u _ hS, dirDeriv_fst_smul u hD]

/-- Multiplying the translation operator by `r` isolates the smoothed trace. -/
theorem traceLift_translationOp (k : ℕ) (S : Point n → E) (p : Point n)
    (hk : 2 ≤ k) (hp : 0 < p.1) (h : ContDiffAt ℝ 2 S p) :
    p.1 • translationOp k (traceLift k S) p =
      S p + ((k : ℝ) - 1)⁻¹ •
        ((((k : ℝ) + 1) * p.1) • dirDeriv (radialDir n) S p +
          p.1 ^ 2 •
            (dirDeriv (radialDir n) (dirDeriv (radialDir n) S) p +
              ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) S) p)) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : (k : ℝ) - 1 ≠ 0 := by linarith only [hk']
  have hrr :
      dirDeriv (radialDir n) (dirDeriv (radialDir n) (traceLift k S)) p =
        ((k : ℝ) - 1)⁻¹ •
          (dirDeriv (radialDir n) S p +
            (dirDeriv (radialDir n) S p +
              p.1 • dirDeriv (radialDir n) (dirDeriv (radialDir n) S) p)) := by
    simpa only [radialDir, one_smul] using
      dirDeriv_traceLift_twice k S p (radialDir n) (radialDir n) h
  have htt (i : Fin n) :
      dirDeriv (tangentDir i) (dirDeriv (tangentDir i) (traceLift k S)) p =
        ((k : ℝ) - 1)⁻¹ •
          (p.1 • dirDeriv (tangentDir i) (dirDeriv (tangentDir i) S) p) := by
    simpa only [tangentDir, zero_smul, zero_add] using
      dirDeriv_traceLift_twice k S p (tangentDir i) (tangentDir i) h
  have hscale : p.1 * (((k : ℝ) - 1) / p.1) = (k : ℝ) - 1 := by
    field_simp [hp.ne']
  have hdrift (x : E) :
      p.1 • ((((k : ℝ) - 1) / p.1) • (((k : ℝ) - 1)⁻¹ • x)) = x := by
    rw [smul_smul, hscale, smul_smul, mul_inv_cancel₀ hk₀, one_smul]
  have hunit (x : E) : ((k : ℝ) - 1)⁻¹ • (((k : ℝ) - 1) • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hk₀, one_smul]
  unfold translationOp
  rw [hrr, traceLift_radial k S p (h.differentiableAt (by decide))]
  simp only [htt, ← Finset.smul_sum]
  rw [smul_add, smul_add, hdrift, ← hunit (p.1 • dirDeriv (radialDir n) S p)]
  module

private theorem dirDeriv_radialProduct_twice (V : Point n → E) (p u v : Point n)
    (h : ContDiffAt ℝ 2 V p) :
    dirDeriv u (dirDeriv v (radialProduct V)) p =
      v.1 • dirDeriv u V p +
        (u.1 • dirDeriv v V p + p.1 • dirDeriv u (dirDeriv v V) p) := by
  have hlift : traceLift 2 V = radialProduct V := by
    funext q
    norm_num [traceLift, radialProduct]
  have hc : (((2 : ℕ) : ℝ) - 1)⁻¹ = 1 := by norm_num
  simpa only [hlift, hc, one_smul] using dirDeriv_traceLift_twice 2 V p u v h

/-- The radial-radial product identity for multiplication by the radial coordinate. -/
theorem radialProduct_rr (V : Point n → E) (p : Point n) (h : ContDiffAt ℝ 2 V p) :
    p.1 • dirDeriv (radialDir n) (dirDeriv (radialDir n) V) p =
      dirDeriv (radialDir n) (dirDeriv (radialDir n) (radialProduct V)) p -
        (2 : ℝ) • dirDeriv (radialDir n) V p := by
  rw [dirDeriv_radialProduct_twice V p (radialDir n) (radialDir n) h]
  simp only [radialDir, one_smul]
  module

/-- The radial-tangential product identity for multiplication by the radial coordinate. -/
theorem radialProduct_rt (V : Point n → E) (p : Point n) (i : Fin n)
    (h : ContDiffAt ℝ 2 V p) :
    p.1 • dirDeriv (radialDir n) (dirDeriv (tangentDir i) V) p =
      dirDeriv (radialDir n) (dirDeriv (tangentDir i) (radialProduct V)) p -
        dirDeriv (tangentDir i) V p := by
  rw [dirDeriv_radialProduct_twice V p (radialDir n) (tangentDir i) h]
  simp only [tangentDir, radialDir, zero_smul, zero_add, one_smul]
  module

/-- The tangential-tangential product identity for multiplication by the radial coordinate. -/
theorem radialProduct_tt (V : Point n → E) (p : Point n) (i j : Fin n)
    (h : ContDiffAt ℝ 2 V p) :
    p.1 • dirDeriv (tangentDir i) (dirDeriv (tangentDir j) V) p =
      dirDeriv (tangentDir i) (dirDeriv (tangentDir j) (radialProduct V)) p := by
  rw [dirDeriv_radialProduct_twice V p (tangentDir i) (tangentDir j) h]
  simp only [tangentDir, zero_smul, zero_add]

end

end Schauder
