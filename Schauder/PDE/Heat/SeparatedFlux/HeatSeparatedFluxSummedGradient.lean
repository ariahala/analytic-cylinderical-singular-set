import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxPotentialDerivative
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxColumnGradientSize
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxColumnGradientHolder

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- The summed unit-time separated flux potential has a spatial derivative
with size and Hölder bounds independent of the target dimension. -/
theorem exists_heatSeparatedFlux_unitTime_summed_gradient_bound
    {n : ℕ} (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (F : Fin n → Vec n → Vec m) (B : ℝ≥0),
      (∀ i, AEStronglyMeasurable (F i) volume) →
      (∀ i, HasCompactSupport (F i)) →
      (∀ i, ∀ᵐ y ∂volume, ‖F i y‖ ≤ (B : ℝ)) →
      (∀ i, ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)),
        F i y = 0) →
      let Ω' := Metric.ball (0 : Vec n) (3 / 4)
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      let P (i : Fin n) (x : Vec n) : Vec m :=
        ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
          fderiv ℝ (heatKernel t) (x - y) (e i) • F i y
      let D (i : Fin n) (x : Vec n) := fderiv ℝ (P i) x
      let W (x : Vec n) : Vec m := ∑ i : Fin n, P i x
      (∀ x ∈ Ω', HasFDerivAt W (∑ i : Fin n, D i x) x) ∧
        (∀ x ∈ Ω', ‖fderiv ℝ W x‖ ≤ ((C * B : ℝ≥0) : ℝ)) ∧
        HolderOnWith (C * B) α (fderiv ℝ W) Ω' := by
  have hn (i : Fin n) : 1 ≤ n := by
    have hi := i.isLt
    omega
  have hsizeExists (i : Fin n) := norm_fderiv_heatSeparatedFlux_column_le (hn i)
  choose S hS using hsizeExists
  have hholderExists (i : Fin n) := holderOnWith_fderiv_heatSeparatedFlux_column α hα₀ hα₁ hδ i
  choose K hK using hholderExists
  let Q (i : Fin n) : ℝ≥0 := S i / ⟨δ ^ 2, sq_nonneg δ⟩
  let C : ℝ≥0 := (∑ i : Fin n, Q i) + ∑ i : Fin n, K i
  have hQC : (∑ i : Fin n, Q i) ≤ C := le_add_of_nonneg_right zero_le
  have hKC : (∑ i : Fin n, K i) ≤ C := le_add_of_nonneg_left zero_le
  refine ⟨C, ?_⟩
  intro m F B hF hcompact hB hzero
  let Ω' := Metric.ball (0 : Vec n) (3 / 4)
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let P (i : Fin n) (x : Vec n) : Vec m :=
    ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
      fderiv ℝ (heatKernel t) (x - y) (e i) • F i y
  let D (i : Fin n) (x : Vec n) := fderiv ℝ (P i) x
  let W (x : Vec n) : Vec m := ∑ i : Fin n, P i x
  change (∀ x ∈ Ω', HasFDerivAt W (∑ i : Fin n, D i x) x) ∧
    (∀ x ∈ Ω', ‖fderiv ℝ W x‖ ≤ ((C * B : ℝ≥0) : ℝ)) ∧
    HolderOnWith (C * B) α (fderiv ℝ W) Ω'
  have hsep (i : Fin n) (x : Vec n) (hx : x ∈ Ω') :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x - y‖ < δ}, F i y = 0 := by
    have hnear : MeasurableSet {y : Vec n | ‖x - y‖ < δ} :=
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    have hz := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 (hzero i)
    refine (ae_restrict_iff' hnear).2 ?_
    filter_upwards [hz] with y hy hxy
    apply hy
    have hx' : ‖x‖ < (3 / 4 : ℝ) := by
      change dist x (0 : Vec n) < (3 / 4 : ℝ) at hx
      simpa only [dist_zero_right] using hx
    change ‖x - y‖ < δ at hxy
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hx', hxy, htri]
  have hD (i : Fin n) (x : Vec n) (hx : x ∈ Ω') :
      HasFDerivAt (P i) (D i x) x := by
    obtain ⟨L, hL, _⟩ := hasFDerivAt_heatSeparatedFlux_unitTime_potential
      (hn i) (0 : Vec n) (3 / 4) i hδ (hF i) (hcompact i) (hB i) (hsep i) x hx
    have hPi : HasFDerivAt (P i) L x := hL
    change HasFDerivAt (P i) (fderiv ℝ (P i) x) x
    rw [hPi.fderiv]
    exact hPi
  have hW (x : Vec n) (hx : x ∈ Ω') :
      HasFDerivAt W (∑ i : Fin n, D i x) x := by
    change HasFDerivAt (fun z => ∑ i : Fin n, P i z) (∑ i : Fin n, D i x) x
    exact HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hD i x hx)
  have hW_eq (x : Vec n) (hx : x ∈ Ω') :
      fderiv ℝ W x = ∑ i : Fin n, D i x := (hW x hx).fderiv
  have hcolSize (i : Fin n) (x : Vec n) (hx : x ∈ Ω') :
      ‖D i x‖ ≤ ((Q i * B : ℝ≥0) : ℝ) := by
    calc
      ‖D i x‖ ≤ (S i : ℝ) * (B : ℝ) / δ ^ 2 :=
        hS i m i hδ (hF i) (hcompact i) (hB i) (hzero i) x hx
      _ = _ := by
        change (S i : ℝ) * (B : ℝ) / δ ^ 2 = ((S i : ℝ) / δ ^ 2) * (B : ℝ)
        ring
  have hcolHolder (i : Fin n) : HolderOnWith (K i * B) α (D i) Ω' :=
    hK i m (F i) B (hF i) (hcompact i) (hB i) (hsep i)
  have hsum_mul (A : Fin n → ℝ≥0) :
      (∑ i : Fin n, ((A i * B : ℝ≥0) : ℝ)) =
        (((∑ i : Fin n, A i) * B : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_sum, Finset.sum_mul]
  have hmul_le {a b : ℝ≥0} (hab : a ≤ b) :
      ((a * B : ℝ≥0) : ℝ) ≤ ((b * B : ℝ≥0) : ℝ) := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [NNReal.coe_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right hab' B.coe_nonneg
  refine ⟨hW, ?_, ?_⟩
  · intro x hx
    rw [hW_eq x hx]
    calc
      ‖∑ i : Fin n, D i x‖ ≤ ∑ i : Fin n, ‖D i x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ((Q i * B : ℝ≥0) : ℝ) :=
        Finset.sum_le_sum fun i _ => hcolSize i x hx
      _ = (((∑ i : Fin n, Q i) * B : ℝ≥0) : ℝ) := hsum_mul Q
      _ ≤ ((C * B : ℝ≥0) : ℝ) := hmul_le hQC
  · intro x hx y hy
    have hα : 0 ≤ (α : ℝ) := α.coe_nonneg
    let r : ℝ := dist x y ^ (α : ℝ)
    have hr : 0 ≤ r := Real.rpow_nonneg dist_nonneg _
    have hcast (a : ℝ≥0) :
        ENNReal.ofReal ((a : ℝ) * r) = (a : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
      change ENNReal.ofReal ((a : ℝ) * dist x y ^ (α : ℝ)) = _
      rw [edist_dist, ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα]
    have hcolDiff (i : Fin n) :
        ‖D i x - D i y‖ ≤ ((K i * B : ℝ≥0) : ℝ) * r := by
      have hi : edist (D i x) (D i y) ≤
          ((K i * B : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
        apply hcolHolder i <;> assumption
      rw [← hcast (K i * B), edist_dist, dist_eq_norm] at hi
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (K i * B).coe_nonneg hr)] using h
    have hdist : dist (fderiv ℝ W x) (fderiv ℝ W y) ≤ ((C * B : ℝ≥0) : ℝ) * r := by
      rw [dist_eq_norm, hW_eq x hx, hW_eq y hy, ← Finset.sum_sub_distrib]
      calc
        ‖∑ i : Fin n, (D i x - D i y)‖ ≤ ∑ i : Fin n, ‖D i x - D i y‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ((K i * B : ℝ≥0) : ℝ) * r :=
          Finset.sum_le_sum fun i _ => hcolDiff i
        _ = (((∑ i : Fin n, K i) * B : ℝ≥0) : ℝ) * r := by
          rw [← Finset.sum_mul, hsum_mul K]
        _ ≤ ((C * B : ℝ≥0) : ℝ) * r := mul_le_mul_of_nonneg_right (hmul_le hKC) hr
    change edist (fderiv ℝ W x) (fderiv ℝ W y) ≤
      ((C * B : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ)
    rw [edist_dist, ← hcast (C * B)]
    exact ENNReal.ofReal_le_ofReal hdist

end Schauder
