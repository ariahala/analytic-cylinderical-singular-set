import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSourceNorm

/-! # Differentiated estimates in the manuscript's mixed solution and source norms -/

namespace Schauder.Analyticity
open Metric Module Set TauCeti
open scoped ENNReal NNReal BigOperators
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

variable {l d k n s t : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {α : ℝ≥0} {R : ℝ}

-- Cache the ambient and subspace instances for the nested Sobolev product.
local instance (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance
local instance (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :
    NormedAddCommGroup ↥(simonMixedSolutionSpace A hs k n s α R) := inferInstance
local instance (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :
    NormedSpace ℝ ↥(simonMixedSolutionSpace A hs k n s α R) := inferInstance
local instance (A : LinkAtlas l Γ) (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :
    NormedAddCommGroup (SimonMixedSourceSpace A k n s α R) := inferInstance
local instance (A : LinkAtlas l Γ) (k n s : ℕ) (α : ℝ≥0) (R : ℝ) :
    NormedSpace ℝ (SimonMixedSourceSpace A k n s α R) := inferInstance

/-- Operator bounds on the solution subspace give the manuscript's mixed norm bound
in genuine weak-triple directions, including order zero. -/
private theorem mixed_iterated_apply_le {j : ℕ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hα : 0 < α)
    (B : (simonMixedSolutionSpace A hs k n s α R) [×j]→L[ℝ] SimonMixedSourceSpace A k n s α R)
    (hB : ‖B‖ ≤ (j.factorial:ℝ) * (C * L^j))
    (Z : Fin j → SimonWeakTranslationTrial A k n s R) (hZ : ∀ i, (Z i).mixedSeminorm α < ⊤) :
    SimonMixedSourceSpace.mixedY (B (fun i => (Z i).mixedSolution hs hα (hZ i))) ≤
      ENNReal.ofReal ((j.factorial:ℝ)*((24*C)*(2*L)^j) * ∏ i, ((Z i).mixedSeminorm α).toReal) := by
  let z i := (Z i).mixedSolution hs hα (hZ i)
  have hp : ∏ i, ‖z i‖ ≤ ∏ i, 2*((Z i).mixedSeminorm α).toReal :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ((Z i).holderArguments_spec hα (hZ i)).2)
  apply (SimonMixedSourceSpace.mixedY_le (A := A) (k := k) (n := n) (s := s)
    (α := α) (R := R) (B z)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    6 * ‖B z‖ ≤ 6 * (‖B‖ * ∏ i, ‖z i‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm z) (by norm_num)
    _ ≤ 6 * (((j.factorial:ℝ) * (C * L^j)) * ∏ i, 2*((Z i).mixedSeminorm α).toReal) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hB hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (by positivity)) (by norm_num)
    _ = (j.factorial:ℝ)*((6*C)*(2*L)^j) * ∏ i, ((Z i).mixedSeminorm α).toReal := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hC] : 6*C ≤ 24*C)
        (pow_nonneg (by positivity) j)) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- The linearization has an extra factor of the base trial's mixed norm. -/
private theorem mixed_linear_apply_le {C : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (B : simonMixedSolutionSpace A hs k n s α R →L[ℝ] SimonMixedSourceSpace A k n s α R)
    (T Z : SimonWeakTranslationTrial A k n s R) (hT : T.mixedSeminorm α < ⊤)
    (hZ : Z.mixedSeminorm α < ⊤) (hB : ‖B‖ ≤ C * ‖T.mixedSolution hs hα hT‖) :
    SimonMixedSourceSpace.mixedY (B (Z.mixedSolution hs hα hZ)) ≤
      ENNReal.ofReal ((24*C)*(T.mixedSeminorm α).toReal*(Z.mixedSeminorm α).toReal) := by
  apply (SimonMixedSourceSpace.mixedY_le (A := A) (k := k) (n := n) (s := s)
    (α := α) (R := R) (B (Z.mixedSolution hs hα hZ))).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    6 * ‖B (Z.mixedSolution hs hα hZ)‖ ≤ 6 * (‖B‖ * ‖Z.mixedSolution hs hα hZ‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) (by norm_num)
    _ ≤ 6 * ((C*(2*(T.mixedSeminorm α).toReal))*(2*(Z.mixedSeminorm α).toReal)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (hB.trans (mul_le_mul_of_nonneg_left (T.holderArguments_spec hα hT).2 hC))
        (Z.holderArguments_spec hα hZ).2 (norm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The two differentiated estimates in the original mixed norms at a weak
trial. The final implication inserts the initial mixed bound into the
linearized estimate. -/
def SimonWeakTranslationTrial.HasMixedDerivativeEstimates
    (T : SimonWeakTranslationTrial A k n s R) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα : 0 < α) (w : simonMixedSolutionSpace A hs k n s α R)
    (Q : simonMixedSolutionSpace A hs k n s α R → SimonMixedSourceSpace A k n s α R)
    (K Λ : ℝ) : Prop :=
  (∀ (j : ℕ) (Z : Fin j → SimonWeakTranslationTrial A k n s R)
      (hZ : ∀ i, (Z i).mixedSeminorm α < ⊤),
    SimonMixedSourceSpace.mixedY (iteratedFDeriv ℝ j Q w (fun i => (Z i).mixedSolution hs hα (hZ i))) ≤
      ENNReal.ofReal ((j.factorial:ℝ)*(K*Λ^j) * ∏ i, ((Z i).mixedSeminorm α).toReal)) ∧
  ∀ (Z : SimonWeakTranslationTrial A k n s R) (hZ : Z.mixedSeminorm α < ⊤),
    let Y := SimonMixedSourceSpace.mixedY ((fderiv ℝ Q w) (Z.mixedSolution hs hα hZ))
    Y ≤ ENNReal.ofReal (K*(T.mixedSeminorm α).toReal*(Z.mixedSeminorm α).toReal) ∧
      ∀ C₀ ε : ℝ, (T.mixedSeminorm α).toReal ≤ C₀*ε →
        Y ≤ ENNReal.ofReal ((K*C₀)*ε*(Z.mixedSeminorm α).toReal)

private theorem IsAnalyticMixedMap.enlarge_with_identification
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q : X → Y} {r C L : ℝ} {P P' : Prop}
    (h : IsAnalyticMixedMap Q r C L P) (hC : 0 ≤ C) (hL : 0 ≤ L) (hP : P') :
    IsAnalyticMixedMap Q r (24*C) (2*L) P' := by
  have hC' : C ≤ 24*C := by linarith only [hC]
  have hL' : L ≤ 2*L := by linarith only [hL]
  refine ⟨h.analytic, h.map_zero, h.derivative_zero, ?_, ?_, hP⟩
  · intro w hw j
    exact (h.factorial_bound w hw j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hC' (pow_le_pow_left₀ hL hL' j) (pow_nonneg hL _) (by positivity)) (by positivity))
  · intro w hw
    exact (h.linear_bound w hw).trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _))

private theorem mixedDerivativeEstimates_of_operator_bounds
    (T : SimonWeakTranslationTrial A k n s R) (hα : 0 < α) (hT : T.mixedSeminorm α < ⊤)
    (Q : simonMixedSolutionSpace A hs k n s α R → SimonMixedSourceSpace A k n s α R)
    (C L : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hfactor : ∀ j : ℕ, ‖iteratedFDeriv ℝ j Q (T.mixedSolution hs hα hT)‖ ≤
      (j.factorial : ℝ) * (C*L^j))
    (hlinear : ‖fderiv ℝ Q (T.mixedSolution hs hα hT)‖ ≤ C*‖T.mixedSolution hs hα hT‖) :
    T.HasMixedDerivativeEstimates hs hα (T.mixedSolution hs hα hT) Q (24*C) (2*L) := by
  let w := T.mixedSolution hs hα hT
  constructor
  · intro j Z hZ
    exact mixed_iterated_apply_le (l := l) (d := d) (k := k) (n := n)
      (s := s) (Γ := Γ) (A := A) (hs := hs) (α := α) (R := R) (j := j) (C := C) (L := L)
      hC.le hL.le hα _ (hfactor j) Z hZ
  · intro Z hZ Y
    have hbound := mixed_linear_apply_le (l := l) (d := d) (k := k) (n := n)
      (s := s) (Γ := Γ) (A := A) (hs := hs) (α := α) (R := R) (C := C) hC.le hα
      _ T Z hT hZ hlinear
    refine ⟨hbound, fun C₀ ε hsmall => hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_assoc (24*C) C₀ ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity))
      ENNReal.toReal_nonneg


variable [CompactSpace Γ]

set_option maxHeartbeats 6000000 in
/-- Factorial and small-linearization estimates for the projected minimal-submanifold
system. Every cylinder radius and positive exponent uses the same constants. The last
estimate applies the initial mixed bound to the first derivative. -/
theorem HasSimonGaugeModelGeometry.exists_physicalMixedSource_derivative_estimates
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k = l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((t+3:ℕ):ℝ)) :
    ∃ (δ : ℝ≥0) (r K Λ : ℝ), 0 < δ ∧ 0 < r ∧ 0 < K ∧ 0 < Λ ∧
      ∀ (α : ℝ≥0) (hα : 0 < α) (R : ℝ),
      ∃ Q : simonMixedSolutionSpace A hs k n (t+3) α R → SimonMixedSourceSpace A k n (t+3) α R,
        IsAnalyticMixedMap Q r K Λ (∀ (T : SimonWeakTranslationTrial A k n (t+3) R) (hT : T.mixedSeminorm α < (δ:ℝ≥0∞)),
          let w := T.mixedSolution hs hα (hT.trans ENNReal.coe_lt_top)
          w ∈ ball 0 r ∧
          (∀ p : JointCylinder n R, T.IsPhysicalMixedSource hs D v hk hl hc ht p.point (Q w p)) ∧
          T.HasMixedDerivativeEstimates hs hα w Q K Λ) := by
  let source := hg.exists_analyticMixedSource hU h₀ hv chart D hk hl hc hint ht
  let δ := source.choose
  let radii := source.choose_spec
  let r := radii.choose
  let coeff := radii.choose_spec
  let C := coeff.choose
  let growth := coeff.choose_spec
  let L := growth.choose
  have cert := growth.choose_spec
  have hC : 0 < C := cert.2.2.1
  have hL : 0 < L := cert.2.2.2.1
  refine ⟨δ,r,24*C,2*L,cert.1,cert.2.1,mul_pos (by norm_num) hC,mul_pos (by norm_num) hL,?_⟩
  intro α hα R
  let family := cert.2.2.2.2 α hα R
  let Q := family.choose
  have hQ := family.choose_spec
  refine ⟨Q,hQ.enlarge_with_identification hC.le hL.le ?_⟩
  intro T hT w
  have hphys := hQ.identifies T hT
  have hw := hphys.1
  exact ⟨hw,hphys.2,mixedDerivativeEstimates_of_operator_bounds T hα
    (hT.trans ENNReal.coe_lt_top) Q C L hC hL (hQ.factorial_bound w hw) (hQ.linear_bound w hw)⟩

end
end Schauder.Analyticity
