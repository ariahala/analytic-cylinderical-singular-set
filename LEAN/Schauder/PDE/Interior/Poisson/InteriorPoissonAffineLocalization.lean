import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonFirstGradient
import Schauder.PDE.Interior.Poisson.InteriorPoissonDirectionalWeakIdentity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

private noncomputable def poissonAffineDirection {d : ℕ}
    (f : Vec d → ℝ) (e : Vec d) (x : Vec d) : ℝ :=
  fderiv ℝ f x e

private noncomputable def poissonAffineLap {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
  ∑ i : Fin d, poissonAffineDirection (poissonAffineDirection f (e i)) (e i) x

private theorem poissonAffineDirection_smooth {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (e : Vec d) :
    ContDiff ℝ ∞ (poissonAffineDirection f e) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := by
    first
    | exact hf.fderiv_right (by simp)
    | exact hf.fderiv (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp h

private theorem poissonAffineDirection_comp {d : ℕ} {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (c e x : Vec d) (k : ℝ) :
    poissonAffineDirection (fun z => f (k • (z - c))) e x =
      k • poissonAffineDirection f e (k • (x - c)) := by
  have hA : HasFDerivAt (fun z : Vec d => k • (z - c))
      (k • ContinuousLinearMap.id ℝ (Vec d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul k
  have h := (hf (k • (x - c))).hasFDerivAt.comp x hA
  change fderiv ℝ (f ∘ (fun z : Vec d => k • (z - c))) x e = _
  rw [h.fderiv]
  change fderiv ℝ f (k • (x - c)) (k • e) =
    k • fderiv ℝ f (k • (x - c)) e
  exact map_smul (fderiv ℝ f (k • (x - c))) k e

private theorem poissonAffineDirection_const_smul {d : ℕ} {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (e x : Vec d) (k : ℝ) :
    poissonAffineDirection (fun z => k • f z) e x = k • poissonAffineDirection f e x := by
  exact congrArg (fun L : Vec d →L[ℝ] ℝ => L e)
    ((hf x).hasFDerivAt.const_smul k).fderiv

private theorem poissonAffineDirection_zero_off {d : ℕ} {K : Set (Vec d)}
    (hK : IsClosed K) {f : Vec d → ℝ} (hf : ∀ x ∉ K, f x = 0)
    (e x : Vec d) (hx : x ∉ K) :
    poissonAffineDirection f e x = 0 := by
  have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hf y hy
  have hconst : HasFDerivAt (fun _ : Vec d => (0 : ℝ)) (0 : Vec d →L[ℝ] ℝ) x := by
    apply hasFDerivAt_const
  change fderiv ℝ f x e = 0
  rw [heq.fderiv_eq, hconst.fderiv, ContinuousLinearMap.zero_apply]

private theorem poissonAffine_zero_off_support {d : ℕ} {f : Vec d → ℝ}
    {x : Vec d} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h
  exact hx (subset_closure h)

private theorem poissonAffineLap_zero_off_support {d : ℕ} {f : Vec d → ℝ}
    {x : Vec d} (hx : x ∉ tsupport f) : poissonAffineLap f x = 0 := by
  let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
  change (∑ i : Fin d, poissonAffineDirection (poissonAffineDirection f (e i)) (e i) x) = 0
  apply Finset.sum_eq_zero
  intro i _
  exact poissonAffineDirection_zero_off isClosed_closure
    (fun y hy => poissonAffineDirection_zero_off isClosed_closure
      (fun z hz => poissonAffine_zero_off_support hz) (e i) y hy) (e i) x hx

private theorem poissonAffine_integral_eq_full {d m : ℕ} {B : Set (Vec d)}
    (hB : MeasurableSet B) {f : Vec d → Vec m} (hf : ∀ x ∉ B, f x = 0) :
    (∫ x in B, f x ∂volume) = ∫ x, f x ∂volume := by
  rw [← integral_indicator hB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, hf x hx]

private theorem poissonAffine_integral_comp {d m : ℕ}
    (f : Vec d → Vec m) (c : Vec d) (ρ : ℝ) :
    (∫ y, f (c + ρ • y) ∂volume) =
      |(ρ ^ Module.finrank ℝ (Vec d))⁻¹| • (∫ x, f x ∂volume) := by
  have htranslate : (∫ x, f (x + c) ∂volume) = ∫ x, f x ∂volume := by
    first
    | exact integral_add_right_eq_self (μ := volume) f c
    | exact integral_add_right_eq_self f c
    | apply integral_add_right_eq_self
    | rw [show (fun x => f (x + c)) = (fun x => f (c + x)) from
        funext fun x => congrArg f (add_comm x c)]
      apply integral_add_left_eq_self
  have hscale : (∫ y, f (ρ • y + c) ∂volume) =
      |(ρ ^ Module.finrank ℝ (Vec d))⁻¹| • (∫ x, f (x + c) ∂volume) := by
    first
    | exact integral_comp_smul (μ := volume) (fun x => f (x + c)) ρ
    | exact Measure.integral_comp_smul (μ := volume) (fun x => f (x + c)) ρ
    | apply integral_comp_smul
    | apply Measure.integral_comp_smul
  simpa only [add_comm c, htranslate] using hscale

/-- A weak Poisson identity on a measurable set pulls back to the unit ball
under `y ↦ c + ρ • y`, with the forcing multiplied by `ρ ^ 2`. -/
theorem weakPoisson_affine_pullback_of_ball_subset
    {d m : ℕ} (u F : Vec d → Vec m) (c : Vec d) (ρ : ℝ)
    {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    (hρ : 0 < ρ) (hball : Metric.ball c ρ ⊆ Ω)
    (hPoisson :
      ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ω →
        let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
        (∫ x in Ω, (∑ i : Fin d,
          fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) x (e i)) • u x ∂volume) =
          ∫ x in Ω, ψ x • F x ∂volume) :
    ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 1 →
      let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ y in Metric.ball 0 1, (∑ i : Fin d,
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) y (e i)) • u (c + ρ • y) ∂volume) =
        ∫ y in Metric.ball 0 1, φ y • ((ρ ^ 2) • F (c + ρ • y)) ∂volume := by
  intro φ hφ hφc hφB
  let B : Set (Vec d) := Metric.ball 0 1
  let k : ℝ := ρ⁻¹
  let S (y : Vec d) : Vec d := c + ρ • y
  let T (x : Vec d) : Vec d := k • (x - c)
  let ψ (x : Vec d) : ℝ := φ (T x)
  have hSsub (y : Vec d) : S y - c = ρ • y := by
    dsimp only [S]
    abel
  have hTS (y : Vec d) : T (S y) = y := by
    change k • (S y - c) = y
    rw [hSsub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hST (x : Vec d) : S (T x) = x := by
    change c + ρ • (k • (x - c)) = x
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  have hSB (y : Vec d) (hy : y ∈ B) : S y ∈ Ω := by
    apply hball
    have hy' : ‖y‖ < 1 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hy)
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm, hSsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy' hρ
  have hT : ContDiff ℝ ∞ T := by
    have hsub : ContDiff ℝ ∞ (fun x : Vec d => x - c) :=
      (contDiff_id : ContDiff ℝ ∞ (id : Vec d → Vec d)).sub
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec d => c))
    have hkconst : ContDiff ℝ ∞ (fun _ : Vec d => k) := contDiff_const
    exact hkconst.smul hsub
  have hS : Continuous S := by
    have hscale : Continuous (fun y : Vec d => ρ • y) :=
      (continuous_id : Continuous (id : Vec d → Vec d)).const_smul ρ
    exact (continuous_const : Continuous (fun _ : Vec d => c)).add hscale
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp hT
  have hψK : tsupport ψ ⊆ S '' tsupport φ := by
    have hK : IsCompact (S '' tsupport φ) := hφc.isCompact.image hS
    apply closure_minimal _ hK.isClosed
    intro x hx
    change φ (T x) ≠ 0 at hx
    exact ⟨T x, subset_closure hx, hST x⟩
  have hψc : HasCompactSupport ψ :=
    (hφc.isCompact.image hS).of_isClosed_subset isClosed_closure hψK
  have hψB : tsupport ψ ⊆ Ω := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hψK hx
    exact hSB y (hφB hy)
  have hψS (y : Vec d) : ψ (S y) = φ y := congrArg φ (hTS y)
  let D := @poissonAffineDirection d
  have hsecond (e y : Vec d) :
      D (D ψ e) e (S y) = k ^ 2 * D (D φ e) e y := by
    have hD : ContDiff ℝ ∞ (D φ e) := poissonAffineDirection_smooth hφ e
    have hfirst : D ψ e = fun x => k • D φ e (T x) := by
      funext x
      exact poissonAffineDirection_comp (hφ.differentiable (by simp)) c e x k
    have hcomp : D (fun x => D φ e (T x)) e (S y) = k • D (D φ e) e (T (S y)) :=
      poissonAffineDirection_comp (hD.differentiable (by simp)) c e (S y) k
    calc
      D (D ψ e) e (S y) = D (fun x => k • D φ e (T x)) e (S y) := by rw [hfirst]
      _ = k • D (fun x => D φ e (T x)) e (S y) :=
        poissonAffineDirection_const_smul ((hD.comp hT).differentiable (by simp)) e (S y) k
      _ = k ^ 2 * D (D φ e) e y := by
        rw [hcomp, hTS]
        change k * (k * D (D φ e) e y) = _
        rw [pow_two, mul_assoc]
  have hlap (y : Vec d) : poissonAffineLap ψ (S y) = k ^ 2 * poissonAffineLap φ y := by
    let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
    change (∑ i : Fin d, D (D ψ (e i)) (e i) (S y)) =
      k ^ 2 * ∑ i : Fin d, D (D φ (e i)) (e i) y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hsecond (e i) y)
  let f (x : Vec d) : Vec m := poissonAffineLap ψ x • u x
  let g (x : Vec d) : Vec m := ψ x • F x
  let p (y : Vec d) : Vec m := poissonAffineLap φ y • u (S y)
  let q (y : Vec d) : Vec m := φ y • ((ρ ^ 2) • F (S y))
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf := poissonAffine_integral_eq_full hΩ (f := f) (fun x hx => by
    change poissonAffineLap ψ x • u x = 0
    rw [poissonAffineLap_zero_off_support (fun ht => hx (hψB ht)), zero_smul])
  have hg := poissonAffine_integral_eq_full hΩ (f := g) (fun x hx => by
    change ψ x • F x = 0
    rw [poissonAffine_zero_off_support (fun ht => hx (hψB ht)), zero_smul])
  have hp := poissonAffine_integral_eq_full hB (f := p) (fun y hy => by
    change poissonAffineLap φ y • u (S y) = 0
    rw [poissonAffineLap_zero_off_support (fun ht => hy (hφB ht)), zero_smul])
  have hq := poissonAffine_integral_eq_full hB (f := q) (fun y hy => by
    change φ y • ((ρ ^ 2) • F (S y)) = 0
    rw [poissonAffine_zero_off_support (fun ht => hy (hφB ht)), zero_smul])
  have hw : (∫ x in Ω, f x ∂volume) = ∫ x in Ω, g x ∂volume :=
    hPoisson ψ hψ hψc hψB
  have hfull : (∫ x, f x ∂volume) = ∫ x, g x ∂volume :=
    hf.symm.trans (hw.trans hg)
  have hfS : (fun y => f (S y)) = fun y => k ^ 2 • p y := by
    funext y
    change poissonAffineLap ψ (S y) • u (S y) =
      k ^ 2 • (poissonAffineLap φ y • u (S y))
    rw [hlap, smul_smul]
  have hkρ : k ^ 2 * ρ ^ 2 = 1 := by
    change ρ⁻¹ ^ 2 * ρ ^ 2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
  have hgS : (fun y => g (S y)) = fun y => k ^ 2 • q y := by
    funext y
    change ψ (S y) • F (S y) = k ^ 2 • (φ y • ((ρ ^ 2) • F (S y)))
    rw [hψS, smul_comm (φ y) (ρ ^ 2), smul_smul, hkρ, one_smul]
  let J : ℝ := |(ρ ^ Module.finrank ℝ (Vec d))⁻¹|
  -- The two changes of variables have the same Jacobian factor.
  have hchange : (∫ y, f (S y) ∂volume) = ∫ y, g (S y) ∂volume :=
    (poissonAffine_integral_comp f c ρ).trans
      ((congrArg (fun v : Vec m => J • v) hfull).trans
        (poissonAffine_integral_comp g c ρ).symm)
  rw [hfS, hgS] at hchange
  have hscaled : k ^ 2 • (∫ y, p y ∂volume) = k ^ 2 • (∫ y, q y ∂volume) := by
    simpa only [integral_smul] using hchange
  have hk : k ^ 2 ≠ 0 := (pow_pos (inv_pos.mpr hρ) _).ne'
  have hresult : (∫ y, p y ∂volume) = ∫ y, q y ∂volume := by
    have hcancel : (k ^ 2)⁻¹ * k ^ 2 = 1 := inv_mul_cancel₀ hk
    have h := congrArg (fun v : Vec m => (k ^ 2)⁻¹ • v) hscaled
    change (k ^ 2)⁻¹ • (k ^ 2 • (∫ y, p y ∂volume)) =
      (k ^ 2)⁻¹ • (k ^ 2 • (∫ y, q y ∂volume)) at h
    simpa only [smul_smul, hcancel, one_smul] using h
  exact hp.trans (hresult.trans hq.symm)

/-- The unit-ball weak Poisson identity pulls back under `y ↦ c + ρ • y`,
with the forcing multiplied by `ρ ^ 2`. This is the test clause of
`interior_weak_poisson_first_gradient`, independent of its size and Hölder premises. -/
theorem weakPoisson_unitBall_affine_pullback
    {d m : ℕ} (u F : Vec d → Vec m) (c : Vec d) (ρ : ℝ)
    (hρ : 0 < ρ) (hball : Metric.ball c ρ ⊆ Metric.ball (0 : Vec d) 1)
    (hPoisson :
      ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball 0 1 →
        let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
        (∫ x in Metric.ball 0 1, (∑ i : Fin d,
          fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) x (e i)) • u x ∂volume) =
          ∫ x in Metric.ball 0 1, ψ x • F x ∂volume) :
    ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 1 →
      let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ y in Metric.ball 0 1, (∑ i : Fin d,
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) y (e i)) • u (c + ρ • y) ∂volume) =
        ∫ y in Metric.ball 0 1, φ y • ((ρ ^ 2) • F (c + ρ • y)) ∂volume := by
  exact weakPoisson_affine_pullback_of_ball_subset u F c ρ
    Metric.isOpen_ball.measurableSet hρ hball hPoisson

end Schauder
