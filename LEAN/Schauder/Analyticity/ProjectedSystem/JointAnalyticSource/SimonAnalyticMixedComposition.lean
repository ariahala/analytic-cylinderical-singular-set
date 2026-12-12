import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSourceNorm
import Schauder.Analyticity.Foundations.SharedAnalysis.SmoothCompositionMajorant

/-! # Ordered-composition estimates for differentiating the physical mixed source -/

namespace Schauder.Analyticity

open Metric Module Set TauCeti
open scoped ContDiff ENNReal NNReal BigOperators
noncomputable section

universe u

/-- The operator norm of an order-`m` derivative divided by `m!`. -/
def factorialOperatorNorm {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ} (M : E [×m]→L[ℝ] Y) : ℝ :=
  ‖M‖ / (m.factorial : ℝ)

/-- The order-`m` derivative of a composition after subtracting the outer linearization
applied to the highest derivative of the inner family. -/
def nonlinearCompositionDerivative {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X → Y) (f : E → X) (x : E) (m : ℕ) : E [×m]→L[ℝ] Y :=
  iteratedFDeriv ℝ m (Q ∘ f) x -
    (fderiv ℝ Q (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)

private theorem analytic_composition_sub_linear_bound
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : X → Y} {f : E → X} {x : E} {r C L : ℝ} {m : ℕ} (hm : 0 < m)
    (ha : AnalyticOnNhd ℝ Q (ball 0 r)) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hj : ∀ w ∈ ball 0 r, ∀ j : ℕ, ‖iteratedFDeriv ℝ j Q w‖ ≤ (j.factorial : ℝ)*(C*L^j))
    (hf : ContDiffAt ℝ m f x) (hx : f x ∈ ball 0 r)
    (Ynorm : Y → ℝ≥0∞) (hY : ∀ y, Ynorm y ≤ ENNReal.ofReal (6*‖y‖)) :
    let a (i : ℕ) := factorialOperatorNorm (iteratedFDeriv ℝ i f x)
    let B := ∑ ν ∈ Finset.range (m-1), (C*L^(ν+2)) * orderedCompositionSum a (ν+2) m
    let M := nonlinearCompositionDerivative Q f x m
    factorialOperatorNorm M ≤ B ∧
      ∀ z : Fin m → E, Ynorm (M z) ≤ ENNReal.ofReal (6 * ((m.factorial : ℝ) * B) * ∏ i, ‖z i‖) := by
  intro a B M
  have hout : ContDiffAt ℝ m Q (f x) :=
    (ha.contDiffOn (n := m) isOpen_ball.uniqueDiffOn).contDiffAt (isOpen_ball.mem_nhds hx)
  have hb : ‖M‖ / (m.factorial : ℝ) ≤ B := by
    apply norm_iteratedFDeriv_comp_sub_linear_div_factorial_le hm hf hout a
      (fun i => C*L^i) (fun i => mul_nonneg hC (pow_nonneg hL i)) _ (fun i _ _ => hj _ hx i)
    intro i _ _
    have hpos : (0:ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr i.factorial_pos
    dsimp only [a,factorialOperatorNorm]
    rw [mul_comm,div_mul_cancel₀ _ hpos.ne']
  refine ⟨hb,fun z => (hY _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hM : ‖M‖ ≤ (m.factorial : ℝ) * B := ((div_le_iff₀ hpos).mp hb).trans_eq (mul_comm _ _)
  calc
    6 * ‖M z‖ ≤ 6 * (‖M‖ * ∏ i, ‖z i‖) := mul_le_mul_of_nonneg_left (M.le_opNorm z) (by norm_num)
    _ ≤ 6 * (((m.factorial : ℝ) * B) * ∏ i, ‖z i‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
set_option cleanup.letToHave false

variable {l d k n s t : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

variable [CompactSpace Γ]

/-- Along every smooth parameter family, the nonlinear part of the differentiated physical
source is bounded by the ordered compositions of the normalized derivatives of the family.
After inserting parameter directions, the same estimate controls the mixed source norm. -/
theorem HasSimonGaugeModelGeometry.exists_physicalMixedSource_composition_estimates
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((t+3:ℕ):ℝ)) :
    ∃ (δ : ℝ≥0) (r C L : ℝ), 0 < δ ∧ 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∀ (α : ℝ≥0) (hα : 0 < α) (R : ℝ),
      ∃ Q : simonMixedSolutionSpace A hs k n (t+3) α R → SimonMixedSourceSpace A k n (t+3) α R,
        IsAnalyticMixedMap Q r C L
          (∀ (T : SimonWeakTranslationTrial A k n (t+3) R) (hT : T.mixedSeminorm α < (δ:ℝ≥0∞)),
            let w := T.mixedSolution hs hα (hT.trans ENNReal.coe_lt_top)
            w ∈ ball 0 r ∧ ∀ p : JointCylinder n R,
              T.IsPhysicalMixedSource hs D v hk hl hc ht p.point (Q w p)) ∧
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
          (f : E → simonMixedSolutionSpace A hs k n (t+3) α R) (x : E) (m : ℕ),
          0 < m → ContDiffAt ℝ m f x → f x ∈ ball 0 r →
          let a (i : ℕ) := factorialOperatorNorm (iteratedFDeriv ℝ i f x)
          let B := ∑ ν ∈ Finset.range (m-1), (C*L^(ν+2)) * orderedCompositionSum a (ν+2) m
          let M := nonlinearCompositionDerivative Q f x m
          factorialOperatorNorm M ≤ B ∧
            ∀ z : Fin m → E, SimonMixedSourceSpace.mixedY (M z) ≤
              ENNReal.ofReal (6 * ((m.factorial : ℝ) * B) * ∏ i, ‖z i‖) := by
  let physical := hg.exists_analyticMixedSource hU h₀ hv chart D hk hl hc hint ht
  let δ := physical.choose
  let r := physical.choose_spec.choose
  let C := physical.choose_spec.choose_spec.choose
  let L := physical.choose_spec.choose_spec.choose_spec.choose
  have bounds := physical.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨δ,r,C,L,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,?_⟩
  intro α hα R
  let family := bounds.2.2.2.2 α hα R
  let Q := family.choose
  have hQ := family.choose_spec
  refine ⟨Q,hQ,?_⟩
  intro E _ _ f x m hm hf hx
  exact analytic_composition_sub_linear_bound (Q := Q) (f := f) (x := x)
    hm hQ.analytic bounds.2.2.1.le bounds.2.2.2.1.le hQ.factorial_bound hf hx
    (SimonMixedSourceSpace.mixedY (A := A) (k := k) (n := n) (s := t+3) (α := α) (R := R))
    (SimonMixedSourceSpace.mixedY_le (A := A) (k := k) (n := n) (s := t+3) (α := α) (R := R))

end
end Schauder.Analyticity
