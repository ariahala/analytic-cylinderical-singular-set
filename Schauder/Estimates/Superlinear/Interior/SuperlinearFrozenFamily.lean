import Schauder.Estimates.Superlinear.Interior.SuperlinearFrozenOperator
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorLocalization

/-! Simultaneous frozen-coefficient Hölder bounds for a finite family of resolvent terms. -/

namespace Schauder

open Set TauCeti BoundedContinuousFunction
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {V : Type*}

private def frozenTermRescale (term : SuperlinearResolventTerm V) (a : ℝ≥0) : ℝ≥0 :=
  match term with
  | .angular => a⁻¹
  | .angularDeriv _ => (NNReal.sqrt a)⁻¹
  | _ => 1

private theorem frozenTermRescale_le (term : SuperlinearResolventTerm V) {a aMin : ℝ≥0}
    (haMin : 0 < aMin) (ha : aMin ≤ a) :
    frozenTermRescale term a ≤ 1 + aMin⁻¹ + (NNReal.sqrt aMin)⁻¹ := by
  cases term with
  | value | deriv | second =>
    simp only [frozenTermRescale]
    exact le_add_right le_self_add
  | angular =>
    exact (inv_anti₀ haMin ha).trans (le_add_right le_add_self)
  | angularDeriv =>
    exact (inv_anti₀ (by positivity : 0 < NNReal.sqrt aMin)
      (NNReal.sqrt_le_sqrt.mpr ha)).trans le_add_self

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem frozenTerm_rescale {m : ℕ} (term : SuperlinearResolventTerm V) (a : ℝ≥0)
    (ha : 0 < a) (eigen : Fin m → ℝ) (u : V → AngularModes m) (x : V) :
    (frozenTermRescale term a : ℝ) • superlinearFrozenTerm term (fun i => (a : ℝ) * eigen i) u x =
      superlinearFrozenTerm term eigen u x := by
  cases term with
  | value | deriv | second => simp [frozenTermRescale, superlinearFrozenTerm]
  | angular =>
    simp only [frozenTermRescale, superlinearFrozenTerm, angularScale_mul_eigenvalues,
      NNReal.coe_inv]
    exact inv_smul_smul₀ (by exact_mod_cast ha.ne') _
  | angularDeriv =>
    simp only [frozenTermRescale, superlinearFrozenTerm, angularScale_sqrt_mul_eigenvalues a.coe_nonneg,
      NNReal.coe_inv, Real.coe_sqrt]
    exact inv_smul_smul₀ (Real.sqrt_pos.2 (by exact_mod_cast ha)).ne' _

/-- One constant controls the selected frozen-coefficient terms after undoing the
angular factors of `a` and `√a`. The constant precedes the spectral truncation. -/
theorem exists_uniform_superlinear_frozen_family_bound {ι κ : Type*} [Fintype ι]
    [Fintype κ] (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (e : OrthonormalBasis ι ℝ V) (terms : κ → SuperlinearResolventTerm V)
    {aMin : ℝ≥0} (haMin : 0 < aMin) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {m : ℕ} {a : ℝ≥0}, aMin ≤ a →
      ∀ (eigen : Fin m → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ (u : V →ᵇ AngularModes m), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ (f : V →ᵇ AngularModes m), (∀ x, f x = u x + (a : ℝ) • angularScale eigen (u x) -
        (Δ (u : V → AngularModes m)) x) →
      ∀ {K : ℝ≥0}, HolderBoundOn α univ f K →
        ∀ k, HolderBoundOn α univ (superlinearFrozenTerm (terms k) eigen u) (C * K) := by
  classical
  choose C hC using fun k => exists_uniform_superlinear_frozen_holder_bound φ hα0 hα1 e (terms k)
  let R : ℝ≥0 := 1 + aMin⁻¹ + (NNReal.sqrt aMin)⁻¹
  let S : ℝ≥0 := ∑ k, C k
  refine ⟨1 + R * (2 * S), le_self_add, ?_⟩
  intro m a ha eigen heigen u hu hsu f hf K hK k
  have ha₀ : 0 < a := haMin.trans_le ha
  have hnorm : ‖f‖ ≤ K := (BoundedContinuousFunction.norm_le K.coe_nonneg).2
    (fun x => hK.norm_le x (mem_univ _))
  have hreq (x : V) : f x = superlinearFrozenSource e (fun i => (a : ℝ) * eigen i) u x := by
    have hd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    rw [hf, superlinearFrozenSource, angularScale_mul_eigenvalues,
      laplacian_eq_sum_fderiv_fderiv_apply e hd]
  obtain ⟨hn, hH⟩ := hC k (fun i => (a : ℝ) * eigen i)
    (fun i => mul_nonneg a.coe_nonneg (heigen i)) u hu hsu f hreq (holderOnWith_univ.mp hK.holder)
  have hnnorm : ‖f‖₊ ≤ K := by exact_mod_cast hnorm
  have hT : HolderBoundOn α univ (superlinearFrozenTerm (terms k) (fun i => (a : ℝ) * eigen i) u)
      (2 * C k * K) := by
    have hle : C k * (‖f‖₊ + K) ≤ 2 * C k * K := by
      calc
        _ ≤ C k * (K + K) := by gcongr
        _ = _ := by ring
    refine ⟨fun x _ => (hn x).trans ?_, (hH.mono hle).holderOnWith univ⟩
    exact_mod_cast hle
  have hR : frozenTermRescale (terms k) a ≤ R := frozenTermRescale_le _ haMin ha
  have hkS : C k ≤ S := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
  have hs := hT.const_smul (frozenTermRescale (terms k) a : ℝ)
  refine (hs.congr fun x _ => frozenTerm_rescale (terms k) a ha₀ eigen u x).mono ?_
  have hscale : ‖(frozenTermRescale (terms k) a : ℝ)‖₊ = frozenTermRescale (terms k) a :=
    NNReal.eq (Real.norm_of_nonneg (frozenTermRescale (terms k) a).coe_nonneg)
  rw [hscale]
  calc
    _ ≤ R * (2 * S * K) := by gcongr
    _ = R * (2 * S) * K := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right le_add_self zero_le

end

end Schauder
