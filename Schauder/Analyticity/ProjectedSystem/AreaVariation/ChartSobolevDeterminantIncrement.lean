import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra

/-! # The determinant increment of a Sobolev matrix field -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Module
open scoped BesselPotentialSpace BigOperators

noncomputable section

/-- Multiply affine factors while retaining only the part containing a
variable factor. The product of their scalar parts is computed separately. -/
private def productIncrement {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : V →L[ℂ] V →L[ℂ] V) (c : ι → ℂ) (u : ι → V) : List ι → V
  | [] => 0
  | i :: js =>
    let q := productIncrement m c u js
    c i • q + (js.map c).prod • u i + m (u i) q

private theorem analyticAt_productIncrement {ι V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (m : V →L[ℂ] V →L[ℂ] V) (c : ι → ℂ) {u : ι → Z → V} {z : Z}
    (hu : ∀ i, AnalyticAt ℂ (u i) z) (js : List ι) :
    AnalyticAt ℂ (fun y => productIncrement m c (fun i => u i y) js) z := by
  induction js with
  | nil => exact analyticAt_const
  | cons i js h =>
    let q (y : Z) := productIncrement m c (fun i => u i y) js
    have hm : AnalyticAt ℂ (fun y => m (u i y) (q y)) z :=
      (m.analyticAt_bilinear (u i z,q z)).comp₂ (hu i) h
    exact ((h.const_smul (c := c i)).add ((hu i).const_smul (c := (js.map c).prod))).add hm

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ}

private theorem ae_productIncrement {ι : Type*} (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (c : ι → ℂ) (u : ι → H^{s}(E)) (js : List ι) :
    ∀ᵐ x ∂(volume : Measure E),
      BesselPotentialSpace.inclusionLp h₀
          (productIncrement (BesselPotentialSpace.mulCLM hs) c u js) x + (js.map c).prod =
        (js.map (fun i => c i + BesselPotentialSpace.inclusionLp h₀ (u i) x)).prod := by
  let L : H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := BesselPotentialSpace.inclusionLp h₀
  let m := BesselPotentialSpace.mulCLM hs
  induction js with
  | nil =>
    change ∀ᵐ x ∂(volume : Measure E), L 0 x + 1 = 1
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure E))] with x hx
    rw [hx, Pi.zero_apply, zero_add]
  | cons i js ih =>
    let q := productIncrement m c u js
    let a := c i • q
    let b := (js.map c).prod • u i
    have hAdd₁ : ⇑(L (a + b + m (u i) q)) =ᵐ[volume] ⇑(L (a + b)) + ⇑(L (m (u i) q)) := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    have hAdd₂ : ⇑(L (a + b)) =ᵐ[volume] ⇑(L a) + ⇑(L b) := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    have hA : ⇑(L a) =ᵐ[volume] c i • ⇑(L q) := by
      rw [show a = c i • q from rfl, map_smul]
      exact Lp.coeFn_smul _ _
    have hB : ⇑(L b) =ᵐ[volume] (js.map c).prod • ⇑(L (u i)) := by
      rw [show b = (js.map c).prod • u i from rfl, map_smul]
      exact Lp.coeFn_smul _ _
    have hP : ⇑(L (m (u i) q)) =ᵐ[volume] fun x => L (u i) x * L q x := by
      simpa only [L, m, BesselPotentialSpace.toLp_inclusion] using
        BesselPotentialSpace.coeFn_toLp_inclusion_mulCLM hs h₀ (u i) q
    change ∀ᵐ x ∂(volume : Measure E), L (a+b+m (u i) q) x + c i * (js.map c).prod =
      (c i + L (u i) x) * (js.map (fun j => c j + L (u j) x)).prod
    filter_upwards [hAdd₁,hAdd₂,hA,hB,hP,ih] with x h₁ h₂ h₃ h₄ h₅ hx
    change L q x + (js.map c).prod = _ at hx
    rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,h₅,← hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem ae_inclusionLp_sum {ι : Type*} (h₀ : 0 ≤ s) (I : Finset ι) (u : ι → H^{s}(E)) :
    ∀ᵐ x ∂(volume : Measure E), BesselPotentialSpace.inclusionLp h₀ (∑ i ∈ I, u i) x =
      ∑ i ∈ I, BesselPotentialSpace.inclusionLp h₀ (u i) x := by
  classical
  let L : H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := BesselPotentialSpace.inclusionLp h₀
  change ∀ᵐ x ∂(volume : Measure E), L (∑ i ∈ I, u i) x = ∑ i ∈ I, L (u i) x
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  | insert i I hi hI =>
    simp only [Finset.sum_insert hi, map_add]
    filter_upwards [Lp.coeFn_add (L (u i)) (L (∑ j ∈ I, u j)),hI] with x hx hy
    rw [hx,Pi.add_apply,hy]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nonconstant part of the determinant of the identity plus a matrix
of chart Sobolev fields. Every summand is formed using only pointwise
Sobolev multiplication, addition and complex scalar multiplication. -/
def chartSobolevDeterminantIncrement (hs : finrank ℝ E < 2 * s)
    (U : Matrix ι ι (H^{s}(E))) : H^{s}(E) :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    productIncrement (BesselPotentialSpace.mulCLM hs)
      (fun i => (1 : Matrix ι ι ℂ) (σ i) i) (fun i => U (σ i) i) Finset.univ.toList

/-- At the zero matrix the determinant increment vanishes. -/
@[simp] theorem chartSobolevDeterminantIncrement_zero
    (hs : finrank ℝ E < 2 * s) :
    chartSobolevDeterminantIncrement hs (0 : Matrix ι ι (H^{s}(E))) = 0 := by
  have hzero (c : ι → ℂ) (js : List ι) :
      productIncrement (BesselPotentialSpace.mulCLM hs) c (fun _ => 0) js = 0 := by
    induction js with
    | nil => rfl
    | cons i js h => simp [productIncrement, h]
  simp [chartSobolevDeterminantIncrement, hzero]

/-- The determinant increment is complex analytic everywhere in the
Sobolev matrix entries. -/
theorem analyticAt_chartSobolevDeterminantIncrement
    (hs : finrank ℝ E < 2 * s) (U : ι → ι → H^{s}(E)) :
    AnalyticAt ℂ (fun V : ι → ι → H^{s}(E) => chartSobolevDeterminantIncrement hs V) U := by
  unfold chartSobolevDeterminantIncrement
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  have hentry (i : ι) : AnalyticAt ℂ (fun V : ι → ι → H^{s}(E) => V (σ i) i) U := by
    let L : (ι → ι → H^{s}(E)) →L[ℂ] H^{s}(E) :=
      (ContinuousLinearMap.proj (φ := fun _ : ι => H^{s}(E)) i).comp
        (ContinuousLinearMap.proj (φ := fun _ : ι => ι → H^{s}(E)) (σ i))
    exact L.analyticAt U
  exact (analyticAt_productIncrement _ _ hentry _).const_smul
    (c := ((Equiv.Perm.sign σ : ℤ) : ℂ))

/-- The canonical `L²` representative is almost everywhere the pointwise
determinant of the identity plus the matrix of representatives, minus one. -/
theorem ae_chartSobolevDeterminantIncrement
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (U : Matrix ι ι (H^{s}(E))) :
    ∀ᵐ x ∂(volume : Measure E),
      BesselPotentialSpace.inclusionLp h₀ (chartSobolevDeterminantIncrement hs U) x =
        Matrix.det (1 + Matrix.of (fun i j => BesselPotentialSpace.inclusionLp h₀ (U i j) x)) - 1 := by
  let L : H^{s}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := BesselPotentialSpace.inclusionLp h₀
  let c (σ : Equiv.Perm ι) (i : ι) := (1 : Matrix ι ι ℂ) (σ i) i
  let u (σ : Equiv.Perm ι) (i : ι) := U (σ i) i
  let q (σ : Equiv.Perm ι) := productIncrement (BesselPotentialSpace.mulCLM hs) (c σ) (u σ)
    (Finset.univ.toList : List ι)
  let ε (σ : Equiv.Perm ι) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hProd : ∀ᵐ x ∂(volume : Measure E), ∀ σ,
      L (q σ) x + ∏ i, c σ i = ∏ i, (c σ i + L (u σ i) x) := by
    refine ae_all_iff.mpr fun σ => ?_
    simpa only [q, L, Finset.prod_map_toList] using
      ae_productIncrement hs h₀ (c σ) (u σ) Finset.univ.toList
  have hSign : ∀ᵐ x ∂(volume : Measure E), ∀ σ, L (ε σ • q σ) x = ε σ * L (q σ) x := by
    refine ae_all_iff.mpr fun σ => ?_
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have hOne : ∑ σ : Equiv.Perm ι, ε σ * ∏ i, c σ i = 1 :=
    (Matrix.det_apply' (1 : Matrix ι ι ℂ)).symm.trans Matrix.det_one
  change ∀ᵐ x ∂(volume : Measure E), L (∑ σ, ε σ • q σ) x =
    (1 + Matrix.of (fun i j => L (U i j) x) : Matrix ι ι ℂ).det - 1
  filter_upwards [ae_inclusionLp_sum h₀ Finset.univ (fun σ => ε σ • q σ),hProd,hSign] with x hSum hp hsign
  rw [hSum,Matrix.det_apply',← hOne,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsign σ, ← mul_sub]
  exact congrArg (fun z => ε σ * z) (eq_sub_of_add_eq (hp σ))

end

end Schauder.Analyticity
