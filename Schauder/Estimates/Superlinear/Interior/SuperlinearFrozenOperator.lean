import Schauder.Estimates.Superlinear.Interior.SuperlinearFourierEstimate
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-! The frozen operator in Proposition 4.4 and its five Fourier multipliers. -/

namespace Schauder

open MeasureTheory TemperedDistribution BoundedContinuousFunction Metric
open scoped ContDiff ENNReal NNReal LineDeriv Laplacian SchwartzMap

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The diagonal angular operator on a finite spectral truncation. -/
def angularScale {m : ℕ} (b : Fin m → ℝ) : AngularModes m →L[ℂ] AngularModes m where
  toFun z := WithLp.toLp 2 (fun i => (b i : ℂ) * z i)
  map_add' x y := by
    apply PiLp.ext
    intro i
    exact mul_add _ _ _
  map_smul' c x := by
    apply PiLp.ext
    intro i
    change (b i : ℂ) * (c * x i) = c * ((b i : ℂ) * x i)
    ring
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul (modeEval i).continuous)

@[simp]
theorem angularScale_apply {m : ℕ} (b : Fin m → ℝ) (z : AngularModes m) (i : Fin m) :
    angularScale b z i = (b i : ℂ) * z i := rfl

/-- Scaling the real angular eigenvalues scales the diagonal operator. -/
theorem angularScale_mul_eigenvalues {m : ℕ} (a : ℝ) (eigen : Fin m → ℝ) (z : AngularModes m) :
    angularScale (fun i => a * eigen i) z = a • angularScale eigen z := by
  apply PiLp.ext
  intro i
  simp only [angularScale_apply, PiLp.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, mul_assoc]

/-- Scaling nonnegative eigenvalues before taking their square roots. -/
theorem angularScale_sqrt_mul_eigenvalues {m : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (eigen : Fin m → ℝ) (z : AngularModes m) :
    angularScale (fun i => √(a * eigen i)) z = √a • angularScale (fun i => √(eigen i)) z := by
  simp only [Real.sqrt_mul ha, angularScale_mul_eigenvalues]

/-- The shifted Laplacian with the frozen angular operator, written in an orthonormal basis. -/
def superlinearFrozenSource {ι : Type*} [Fintype ι] {m : ℕ} (e : OrthonormalBasis ι ℝ V)
    (b : Fin m → ℝ) (u : V → AngularModes m) (x : V) : AngularModes m :=
  u x + angularScale b (u x) -
    ∑ j, fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e j)

/-- The five differentiated or angularly weighted forms of the solution. -/
def superlinearFrozenTerm {m : ℕ} (term : SuperlinearResolventTerm V)
    (b : Fin m → ℝ) (u : V → AngularModes m) (x : V) : AngularModes m :=
  match term with
  | .value => u x
  | .deriv v => fderiv ℝ u x v
  | .angular => angularScale b (u x)
  | .second v w => fderiv ℝ (fun y => fderiv ℝ u y w) x v
  | .angularDeriv v => angularScale (fun i => √(b i)) (fderiv ℝ u x v)

private def directionSymbol (d : V) (ξ : V) : ℂ :=
  (2 * Real.pi * Complex.I) * (inner ℝ ξ d : ℝ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem directionSymbol_hasTemperateGrowth (d : V) :
    (directionSymbol d).HasTemperateGrowth := by
  unfold directionSymbol
  fun_prop

private theorem lineDeriv_eq_directionSymbol (d : V) (u : 𝓢'(V, ℂ)) :
    ∂_{d} u = fourierMultiplierCLM ℂ (directionSymbol d) u := by
  rw [lineDeriv_eq_fourierMultiplierCLM]
  unfold directionSymbol
  rw [show (fun ξ : V => (2 * Real.pi * Complex.I) * (inner ℝ ξ d : ℝ)) =
      (2 * Real.pi * Complex.I : ℂ) • (fun ξ => ((inner ℝ ξ d : ℝ) : ℂ)) from rfl,
    fourierMultiplierCLM_smul (by fun_prop)]
  rfl

private def frozenNumerator (term : SuperlinearResolventTerm V) (b : ℝ) (ξ : V) : ℂ :=
  match term with
  | .value => 1
  | .deriv v => directionSymbol v ξ
  | .angular => (b : ℂ)
  | .second v w => directionSymbol w ξ * directionSymbol v ξ
  | .angularDeriv v => (√b : ℝ) * directionSymbol v ξ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem frozenNumerator_eq (term : SuperlinearResolventTerm V) (b : ℝ) (ξ : V) :
    frozenNumerator term b ξ =
      (match term with
        | .value => 1
        | .deriv v => Complex.I * (2 * Real.pi * inner ℝ v ξ : ℝ)
        | .angular => (b : ℂ)
        | .second v w => -(2 * Real.pi * inner ℝ v ξ * (2 * Real.pi * inner ℝ w ξ) : ℝ)
        | .angularDeriv v => Complex.I * (√b * (2 * Real.pi * inner ℝ v ξ) : ℝ)) := by
  cases term with
  | value | angular => rfl
  | deriv v | angularDeriv v =>
    simp only [frozenNumerator, directionSymbol, real_inner_comm v ξ,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  | second v w =>
    simp only [frozenNumerator, directionSymbol, real_inner_comm v ξ, real_inner_comm w ξ,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc
      _ = Complex.I * Complex.I *
          ((2 : ℂ) * Real.pi * ↑(inner ℝ v ξ) * (2 * Real.pi * ↑(inner ℝ w ξ))) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring

private theorem scalar_multiplier_eq_frozenTerm (term : SuperlinearResolventTerm V)
    {b : ℝ} (hb : 0 ≤ b) (u : 𝓢'(V, ℂ)) :
    fourierMultiplierCLM ℂ (superlinearResolventSymbol term b)
      (-Δ u + (1 + b : ℝ) • u) =
      match term with
      | .value => u
      | .deriv v => ∂_{v} u
      | .angular => (b : ℂ) • u
      | .second v w => ∂_{v} (∂_{w} u)
      | .angularDeriv v => (√b : ℂ) • ∂_{v} u := by
  obtain ⟨A, _, hA⟩ := exists_uniform_superlinear_resolvent_symbol_bounds term
  obtain ⟨hg, hgA⟩ := hA b hb
  have ht : (superlinearResolventSymbol term b).HasTemperateGrowth :=
    .of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hg (m := 0) fun k =>
      ⟨A k, fun x => by simpa only [zero_sub] using hgA k x⟩
  have heq :
      (fun ξ : V => (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + (1 + b) : ℝ) : ℂ)) *
        superlinearResolventSymbol term b = frozenNumerator term b := by
    funext ξ
    have hpositive : 0 < (1 + b + (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) := by positivity
    have hne : (((1 + b + (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpositive.ne'
    rw [Pi.mul_apply, show ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + (1 + b) : ℝ) =
      1 + b + (2 * Real.pi * ‖ξ‖) ^ 2 by ring]
    rw [superlinearResolventSymbol.eq_def, frozenNumerator_eq]
    dsimp only
    rw [← mul_div_assoc, mul_comm _ _, mul_div_cancel_right₀ _ hne]
    rfl
  rw [neg_laplacian_add_smul_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) ht, heq]
  cases term <;> dsimp only [frozenNumerator]
  · change fourierMultiplierCLM ℂ (fun _ : V => (1 : ℂ)) u = u
    rw [fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]
  · exact (lineDeriv_eq_directionSymbol _ u).symm
  · change fourierMultiplierCLM ℂ (fun _ : V => (b : ℂ)) u = (b : ℂ) • u
    rw [fourierMultiplierCLM_const, smul_apply, ContinuousLinearMap.id_apply]
  · rename_i v w
    rw [lineDeriv_eq_directionSymbol v, lineDeriv_eq_directionSymbol w,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (directionSymbol_hasTemperateGrowth w)
        (directionSymbol_hasTemperateGrowth v)]
    rfl
  · rename_i v
    rw [lineDeriv_eq_directionSymbol v, ← smul_apply,
      ← fourierMultiplierCLM_smul (directionSymbol_hasTemperateGrowth v)]
    rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def compactBounded (f : V → F) (hc : Continuous f) (hs : HasCompactSupport f) : V →ᵇ F :=
  ⟨⟨f, hc⟩, isBounded_range_iff.1 (hs.isCompact_range hc).isBounded⟩

private def boundedDistrib : (V →ᵇ F) →L[ℂ] 𝓢'(V, F) :=
  (Lp.toTemperedDistributionCLM F volume ∞).comp (toLpTop volume ℂ)

private theorem boundedDistrib_def (f : V →ᵇ F) :
    boundedDistrib f = (toLpTop volume ℂ f : 𝓢'(V, F)) := rfl

private def boundedFDeriv (f : V →ᵇ F) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (v : V) : V →ᵇ F :=
  compactBounded (fun x => fderiv ℝ f x v)
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hs.fderiv_apply ℝ v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
@[simp]
private theorem boundedFDeriv_apply (f : V →ᵇ F) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (v : V) (x : V) :
    boundedFDeriv f hc hs v x = fderiv ℝ f x v := rfl

private theorem boundedDistrib_boundedFDeriv (f : V →ᵇ F)
    (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : V) :
    boundedDistrib (boundedFDeriv f hc hs v) = ∂_{v} (boundedDistrib f) := by
  rw [boundedDistrib_def, boundedDistrib_def]
  symm
  exact TauCeti.lineDerivOp_toTemperedDistribution_eq_of_contDiff (v := v) hc
    (coeFn_toLpTop volume f) (coeFn_toLpTop volume (boundedFDeriv f hc hs v))

private def boundedFDerivTwo (f : V →ᵇ F) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (v w : V) : V →ᵇ F :=
  let h := hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  boundedFDeriv (boundedFDeriv f h hs w)
    ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const)
    (hs.fderiv_apply ℝ w) v

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
@[simp]
private theorem boundedFDerivTwo_apply (f : V →ᵇ F) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (v w : V) (x : V) :
    boundedFDerivTwo f hc hs v w x = fderiv ℝ (fun y => fderiv ℝ f y w) x v := rfl

private theorem boundedDistrib_boundedFDerivTwo (f : V →ᵇ F)
    (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (v w : V) :
    boundedDistrib (boundedFDerivTwo f hc hs v w) = ∂_{v} (∂_{w} (boundedDistrib f)) := by
  let h := hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  let g := boundedFDeriv f h hs w
  have hg : ContDiff ℝ 1 g :=
    (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hgs : HasCompactSupport g := hs.fderiv_apply ℝ w
  exact (boundedDistrib_boundedFDeriv g hg hgs v).trans <|
    congrArg (fun U : 𝓢'(V, F) => ∂_{v} U) (boundedDistrib_boundedFDeriv f h hs w)

private def boundedAngularScale {m : ℕ} (b : Fin m → ℝ) (f : V →ᵇ AngularModes m) :
    V →ᵇ AngularModes m :=
  f.comp (angularScale b) (angularScale b).lipschitzWith

private theorem boundedDistrib_boundedAngularScale {m : ℕ} (b : Fin m → ℝ)
    (f : V →ᵇ AngularModes m) (i : Fin m) :
    postcompTempered (modeEval i) (boundedDistrib (boundedAngularScale b f)) =
      (b i : ℂ) • postcompTempered (modeEval i) (boundedDistrib f) := by
  rw [show boundedDistrib (boundedAngularScale b f) =
      postcompTempered (angularScale b) (boundedDistrib f) by
    rw [boundedDistrib_def, boundedDistrib_def, postcompTempered_coeLp]
    rfl]
  ext ψ
  change (angularScale b (boundedDistrib f ψ)) i = (b i : ℂ) * (boundedDistrib f ψ) i
  exact angularScale_apply b _ i

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem postcompTempered_lineDeriv {m : ℕ} (i : Fin m)
    (u : 𝓢'(V, AngularModes m)) (v : V) :
    postcompTempered (modeEval i) (∂_{v} u) = ∂_{v} (postcompTempered (modeEval i) u) := by
  ext ψ
  simp only [postcompTempered_apply, lineDerivOp_apply_apply]

private def boundedFrozenTerm {m : ℕ} (term : SuperlinearResolventTerm V)
    (b : Fin m → ℝ) (u : V →ᵇ AngularModes m) (hc : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    V →ᵇ AngularModes m :=
  let h := hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  match term with
  | .value => u
  | .deriv v => boundedFDeriv u h hs v
  | .angular => boundedAngularScale b u
  | .second v w => boundedFDerivTwo u hc hs v w
  | .angularDeriv v => boundedAngularScale (fun i => √(b i)) (boundedFDeriv u h hs v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp]
private theorem boundedFrozenTerm_apply {m : ℕ} (term : SuperlinearResolventTerm V)
    (b : Fin m → ℝ) (u : V →ᵇ AngularModes m) (hc : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (x : V) :
    boundedFrozenTerm term b u hc hs x = superlinearFrozenTerm term b u x := by
  cases term <;> rfl

private theorem boundedDistrib_frozenTerm {ι : Type*} [Fintype ι] {m : ℕ}
    (e : OrthonormalBasis ι ℝ V) (term : SuperlinearResolventTerm V)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (u : V →ᵇ AngularModes m)
    (hc : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (f : V →ᵇ AngularModes m) (heq : ∀ x, f x = superlinearFrozenSource e b u x) :
    boundedDistrib (boundedFrozenTerm term b u hc hs) =
      diagonalFourierMultiplier (fun i => superlinearResolventSymbol term (b i)) (boundedDistrib f) := by
  have hfeq : f = u + boundedAngularScale b u - ∑ j, boundedFDerivTwo u hc hs (e j) (e j) := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [heq, superlinearFrozenSource, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add,
      Pi.add_apply, _root_.sum_apply, boundedFDerivTwo_apply]
    rfl
  have hsource (i : Fin m) :
      postcompTempered (modeEval i) (boundedDistrib f) =
        -Δ (postcompTempered (modeEval i) (boundedDistrib u)) +
          (1 + b i : ℝ) • postcompTempered (modeEval i) (boundedDistrib u) := by
    rw [hfeq, map_sub, map_add, map_sum, laplacian_eq_sum e]
    ext ψ
    have hscale := DFunLike.congr_fun (boundedDistrib_boundedAngularScale b u i) ψ
    simp only [postcompTempered_apply, smul_apply, smul_eq_mul] at hscale
    have hdd (j : ι) :
        modeEval i (boundedDistrib (boundedFDerivTwo u hc hs (e j) (e j)) ψ) =
          (∂_{e j} (∂_{e j} (postcompTempered (modeEval i) (boundedDistrib u)))) ψ := by
      change postcompTempered (modeEval i)
        (boundedDistrib (boundedFDerivTwo u hc hs (e j) (e j))) ψ = _
      rw [boundedDistrib_boundedFDerivTwo, postcompTempered_lineDeriv, postcompTempered_lineDeriv]
    simp only [postcompTempered_apply, sub_apply, add_apply,
      _root_.sum_apply, neg_apply, smul_apply,
      map_add, map_sub, map_sum, hscale, hdd, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_one]
    ring
  have hterm (i : Fin m) :
      postcompTempered (modeEval i) (boundedDistrib (boundedFrozenTerm term b u hc hs)) =
        postcompTempered (modeEval i)
          (diagonalFourierMultiplier (fun i => superlinearResolventSymbol term (b i)) (boundedDistrib f)) := by
    rw [modeEval_diagonalFourierMultiplier, hsource, scalar_multiplier_eq_frozenTerm term (hb i)]
    cases term <;>
      simp only [boundedFrozenTerm, boundedDistrib_boundedFDeriv, boundedDistrib_boundedFDerivTwo,
        boundedDistrib_boundedAngularScale, postcompTempered_lineDeriv]
  ext1 ψ
  apply PiLp.ext
  intro i
  exact DFunLike.congr_fun (hterm i) ψ

/-- The manuscript's frozen-coefficient estimate for each of the five operators.
The constant precedes the angular truncation and the spectral parameters. -/
theorem exists_uniform_superlinear_frozen_holder_bound {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (e : OrthonormalBasis ι ℝ V) (term : SuperlinearResolventTerm V) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (b : Fin m → ℝ), (∀ i, 0 ≤ b i) →
      ∀ (u : V →ᵇ AngularModes m), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ (f : V →ᵇ AngularModes m), (∀ x, f x = superlinearFrozenSource e b u x) →
      ∀ {H : ℝ≥0}, HolderWith H α f →
        (∀ x, ‖superlinearFrozenTerm term b u x‖ ≤ C * (‖f‖ + H)) ∧
          HolderWith (C * (‖f‖₊ + H)) α (superlinearFrozenTerm term b u) := by
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_resolvent_holder_bound φ hα0 hα1 term
  refine ⟨C, fun {m} b hb u hc hs f heq {H} hH => ?_⟩
  obtain ⟨v, hv, hvn, hvH⟩ := hC b hb f hH
  have hrepr : v = boundedFrozenTerm term b u hc hs := by
    apply toTemperedDistribution_toLpTop_injective (μ := (volume : Measure V))
    exact hv.trans (boundedDistrib_frozenTerm e term b hb u hc hs f heq).symm
  subst v
  exact ⟨fun x => by simpa only [boundedFrozenTerm_apply] using
    (norm_coe_le_norm (boundedFrozenTerm term b u hc hs) x).trans hvn,
    by
      rw [← show (⇑(boundedFrozenTerm term b u hc hs) : V → AngularModes m) =
        superlinearFrozenTerm term b u from funext (boundedFrozenTerm_apply term b u hc hs)]
      exact hvH⟩

end

end Schauder
