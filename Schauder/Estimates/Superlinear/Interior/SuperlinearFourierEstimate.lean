import Schauder.Estimates.Superlinear.Interior.SuperlinearFourierMultiplier
import Schauder.Estimates.Superlinear.Interior.SuperlinearFourierSymbols
import TauCeti.Analysis.Holder.Zygmund

/-! The uniform frozen-coefficient Fourier multiplier bound in Proposition 4.4. -/

namespace Schauder

open MeasureTheory TemperedDistribution TauCeti BoundedContinuousFunction
open scoped ENNReal NNReal SchwartzMap

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

private theorem exists_postcomp_besov_norm_le (L : F →L[ℂ] G)
    {φ : ContDiffBump (0 : V)} {s : ℝ} (u : BesovSpace F φ s ∞ ∞) :
    ∃ v : BesovSpace G φ s ∞ ∞, v.toDistr = postcompTempered L u.toDistr ∧ ‖v‖ ≤ ‖L‖ * ‖u‖ := by
  refine BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le
    (fun j => L.compLp (u.block j)) (fun j => ?_) (fun j => ?_)
  · rw [← postcompTempered_littlewoodPaleyBlock, ← u.coe_block, postcompTempered_coeLp]
  · calc
      _ ≤ (2 : ℝ) ^ (s * j) * (‖L‖ * ‖u.block j‖) :=
        mul_le_mul_of_nonneg_left (L.norm_compLp_le _) (by positivity)
      _ = ‖L‖ * ((2 : ℝ) ^ (s * j) * ‖u.block j‖) := mul_left_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (u.rpow_mul_norm_block_le j) (norm_nonneg L)

private def mappedBounded (L : F →L[ℂ] G) (f : V →ᵇ F) : V →ᵇ G :=
  f.comp L L.lipschitzWith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [CompleteSpace F] [CompleteSpace G] in
private theorem norm_mappedBounded_le (L : F →L[ℂ] G) (hL : ‖L‖ ≤ 1) (f : V →ᵇ F) :
    ‖mappedBounded L f‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x => ?_
  exact (L.le_opNorm (f x)).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
    (f.norm_coe_le_norm x))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [CompleteSpace F] [CompleteSpace G] in
private theorem holderWith_mappedBounded {α H : ℝ≥0} (L : F →L[ℂ] G) (hL : ‖L‖ ≤ 1)
    {f : V →ᵇ F} (hf : HolderWith H α f) : HolderWith H α (mappedBounded L f) := by
  have hL' : (‖L‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hL
  intro x y
  exact ((L.lipschitzWith (f x) (f y)).trans
    (mul_le_of_le_one_left' (by exact hL'))).trans (hf x y)

private theorem postcompTempered_bounded (L : F →L[ℂ] G) (f : V →ᵇ F) :
    postcompTempered L (toLpTop volume ℂ f : 𝓢'(V, F)) =
      (toLpTop volume ℂ (mappedBounded L f) : 𝓢'(V, G)) := by
  rw [postcompTempered_coeLp]
  congr 1

private abbrev AllAngularModes := lp (fun m : ℕ => AngularModes m) ∞

private def includeModes (m : ℕ) : AngularModes m →L[ℂ] AllAngularModes :=
  lp.singleContinuousLinearMap ℂ _ ∞ m

private def projectModes (m : ℕ) : AllAngularModes →L[ℂ] AngularModes m :=
  lp.evalCLM ℂ _ ∞ m

private theorem norm_includeModes_le (m : ℕ) : ‖includeModes m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp [includeModes, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]

private theorem norm_projectModes_le (m : ℕ) : ‖projectModes m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖v m‖ ≤ 1 * ‖v‖
  simpa only [one_mul] using lp.norm_apply_le_norm ENNReal.top_ne_zero v m

@[simp]
private theorem projectModes_includeModes (m : ℕ) (v : AngularModes m) :
    projectModes m (includeModes m v) = v := by
  change lp.single ∞ m v m = v
  exact lp.single_apply_self ..

/-- The Hölder-to-Besov conversion uses a common ambient target space. Its constant
can therefore be chosen before the finite truncation. -/
private theorem exists_uniform_holder_to_besov_bound (φ : ContDiffBump (0 : V)) (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (f : V →ᵇ AngularModes m) {H : ℝ≥0}, HolderWith H α f →
      ∃ u : BesovSpace (AngularModes m) φ α ∞ ∞,
        u.toDistr = toLpTop volume ℂ f ∧ ‖u‖ ≤ C * (‖f‖ + H) := by
  obtain ⟨C, hC, h⟩ := BesovSpace.exists_toDistr_eq_and_norm_le_of_holderWith
    (F := AllAngularModes) φ α
  refine ⟨C, hC, fun {m} f H hf => ?_⟩
  let F₀ := mappedBounded (includeModes m) f
  obtain ⟨u, hu, hun⟩ :=
    h F₀ (holderWith_mappedBounded _ (norm_includeModes_le m) hf)
  obtain ⟨v, hv, hvn⟩ := exists_postcomp_besov_norm_le (projectModes m) u
  refine ⟨v, ?_, hvn.trans ?_⟩
  · have hrepr : mappedBounded (projectModes m) F₀ = f :=
      BoundedContinuousFunction.ext fun x => projectModes_includeModes m (f x)
    rw [hv, hu, postcompTempered_bounded, hrepr]
  · calc
      _ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_projectModes_le m)
      _ ≤ _ := hun.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (norm_mappedBounded_le _ (norm_includeModes_le m) f) _) hC)

/-- The Besov-to-Hölder conversion uses the same ambient target space. -/
private theorem exists_uniform_besov_to_holder_bound (φ : ContDiffBump (0 : V))
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (u : BesovSpace (AngularModes m) φ α ∞ ∞), ∃ f : V →ᵇ AngularModes m,
      (toLpTop volume ℂ f : 𝓢'(V, AngularModes m)) = u.toDistr ∧
        ‖f‖ ≤ C * ‖u‖ ∧ HolderWith (C * ‖u‖₊) α f := by
  obtain ⟨C, h⟩ := BesovSpace.exists_toLpTop_eq_and_norm_le_and_holderWith
    (F := AllAngularModes) φ hα0 hα1
  refine ⟨C, fun {m} u => ?_⟩
  obtain ⟨v, hv, hvn⟩ := exists_postcomp_besov_norm_le (includeModes m) u
  obtain ⟨f, hf, hfn, hfh⟩ := h v
  have hle : ‖v‖ ≤ ‖u‖ :=
    hvn.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_includeModes_le m))
  refine ⟨mappedBounded (projectModes m) f, ?_, ?_, ?_⟩
  · rw [← postcompTempered_bounded, hf, hv]
    ext ψ
    simp only [postcompTempered_apply, projectModes_includeModes]
  · exact (norm_mappedBounded_le _ (norm_projectModes_le m) f).trans
      (hfn.trans (mul_le_mul_of_nonneg_left hle C.coe_nonneg))
  · refine (holderWith_mappedBounded _ (norm_projectModes_le m) hfh).mono ?_
    gcongr
    exact_mod_cast hle

/-- **Uniform frozen-coefficient Fourier multiplier bound for Proposition 4.4.**
Each of the five resolvent symbols acts on bounded Hölder data with the same
type of bound for the supremum norm and the Hölder constant. For a fixed base,
exponent, and choice of term, the constant is independent of the truncation
and of every nonnegative spectral parameter `b i = a₀ * λᵢ`. -/
theorem exists_uniform_superlinear_resolvent_holder_bound (φ : ContDiffBump (0 : V))
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (term : SuperlinearResolventTerm V) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (b : Fin m → ℝ), (∀ i, 0 ≤ b i) →
      ∀ (f : V →ᵇ AngularModes m) {H : ℝ≥0}, HolderWith H α f →
        ∃ v : V →ᵇ AngularModes m,
          (toLpTop volume ℂ v : 𝓢'(V, AngularModes m)) =
            diagonalFourierMultiplier (fun i => superlinearResolventSymbol term (b i))
              (toLpTop volume ℂ f : 𝓢'(V, AngularModes m)) ∧
          ‖v‖ ≤ C * (‖f‖ + H) ∧ HolderWith (C * (‖f‖₊ + H)) α v := by
  obtain ⟨A, hA, hsym⟩ := exists_uniform_superlinear_resolvent_symbol_bounds term
  obtain ⟨C₁, hC₁, h₁⟩ := exists_uniform_holder_to_besov_bound φ α
  obtain ⟨C₂, hC₂, h₂⟩ := exists_uniform_diagonal_fourierMultiplier_besov_bound φ A hA
  obtain ⟨C₃, h₃⟩ := exists_uniform_besov_to_holder_bound φ hα0 hα1
  refine ⟨C₃ * C₂.toNNReal * C₁.toNNReal, fun {m} b hb f H hf => ?_⟩
  obtain ⟨u, hu, hun⟩ := h₁ f hf
  obtain ⟨w, hw, hwn⟩ := h₂ (fun i => superlinearResolventSymbol term (b i))
    (fun i => (hsym (b i) (hb i)).1) (fun i => (hsym (b i) (hb i)).2) u
  obtain ⟨v, hv, hvn, hvH⟩ := h₃ w
  have hle : ‖w‖ ≤ (C₂ * C₁) * (‖f‖ + H) := by
    rw [mul_assoc]
    exact hwn.trans (mul_le_mul_of_nonneg_left hun hC₂)
  have hnorm : (C₃ : ℝ) * ‖w‖ ≤
      (↑(C₃ * C₂.toNNReal * C₁.toNNReal) : ℝ) * (‖f‖ + H) := by
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hC₁, Real.coe_toNNReal _ hC₂]
    rw [mul_assoc (C₃ : ℝ) C₂ C₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle C₃.coe_nonneg
  refine ⟨v, by rw [hv, hw, hu], hvn.trans hnorm, hvH.mono ?_⟩
  exact_mod_cast hnorm

end

end Schauder
