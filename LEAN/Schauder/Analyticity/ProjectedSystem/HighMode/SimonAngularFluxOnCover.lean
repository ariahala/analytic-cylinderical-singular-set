import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxSobolevBound
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxWeights
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxModel

/-! # Physical angular flux in the mixed Hölder–Sobolev norm -/

namespace Schauder.Analyticity

open Metric Set Module
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

/-- The flattened chart coordinates of the six independent first-jet slots. -/
abbrev SimonFluxChartInputs (D : AnnularChartCover A) (ι : Type*) (m : ℕ) :=
  Fin D.count → ι → H^{(m : ℝ)}(Vec l)

/-- The angular and ambient components of the physical flux density in each chart. -/
abbrev SimonFluxChartOutputs (D : AnnularChartCover A) (m : ℕ) :=
  Fin D.count → (Fin l × Fin d) → H^{(m : ℝ)}(Vec l)

/-- A Sobolev representative of the full angular flux and of its first-order Taylor
remainder on a common jet ball. All size and difference bounds include the base
Hölder increments and use constants independent of the cylinder radius. -/
structure SimonAngularFluxEstimate (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l + 1)
    (hm : finrank ℝ (Vec l) < 2 * (m : ℝ)) (e : ι → SimonAreaFirstJet P n d l) where
  full : SimonFluxChartInputs D ι m → SimonFluxChartOutputs D m
  remainder : SimonFluxChartInputs D ι m → SimonFluxChartOutputs D m
  radius : ℝ
  radius_pos : 0 < radius
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  pointwise : ∀ u, ‖u‖ < radius → ∀ i a b x, x ∈ closedBall (D.center i) (D.radius i) →
    (∀ t, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i t)).re : ℂ) =
      chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i t)) →
    let j := chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
    (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (full u i (a,b))).re =
      simonAngularFluxComponent A (D.index i) x (J j) a b ∧
    (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (remainder u i (a,b))).re =
      simonAngularFluxComponent A (D.index i) x (J j - J 0 - fderiv ℝ J 0 j) a b
  size : ∀ {N : ℕ} (α : ℝ≥0) (R B : ℝ), 0 ≤ B → B < radius →
    ∀ u : Point N → SimonFluxChartInputs D ι m, cylHolder α R u ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => full (u p)) ≤ ENNReal.ofReal (bound * B) ∧
      cylHolder α R (fun p => remainder (u p)) ≤ ENNReal.ofReal (bound * B^2)
  difference : ∀ {N : ℕ} (α : ℝ≥0) (R B L : ℝ), 0 ≤ B → B < radius → 0 ≤ L →
    ∀ u w : Point N → SimonFluxChartInputs D ι m,
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R w ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => u p - w p) ≤ ENNReal.ofReal L →
      cylHolder α R (fun p => full (u p) - full (w p)) ≤ ENNReal.ofReal (bound * L) ∧
      cylHolder α R (fun p => remainder (u p) - remainder (w p)) ≤ ENNReal.ofReal (bound * B * L)

private theorem fluxHolder_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (W : E →L[ℝ] F)
    {N : ℕ} (α : ℝ≥0) (R : ℝ) (f : Point N → E) {B : ℝ}
    (h : cylHolder α R f ≤ ENNReal.ofReal B) :
    cylHolder α R (fun p => W (f p)) ≤ ENNReal.ofReal (‖W‖ * B) := by
  refine (cylHolder_comp_clm_le W (B := ‖W‖₊) le_rfl α R f).trans ?_
  change (‖W‖₊ : ℝ≥0∞) * cylHolder α R f ≤ ENNReal.ofReal ((‖W‖₊ : ℝ) * B)
  rw [ENNReal.ofReal_mul (‖W‖₊).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right h _

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The normalized Gram area lift supplies the full, metric-weighted flux bound,
including the quadratic and two-point estimates, on every closed chart core. -/
theorem exists_simonAngularFluxEstimate_of_areaLift (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : P → NormalSection Γ) (hv : v 0 = 0)
    (hk : k = l + 1) (m : ℕ) (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ j ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ z : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) j z)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j z) :
    Nonempty (SimonAngularFluxEstimate D v hk hm e) := by
  let J := SimonAreaFirstJet P n d l
  let X := SimonFluxChartInputs D ι m
  let Y := SimonFluxChartOutputs D m
  let w (_ : Fin D.count) (z : Fin l × Fin d) : J := simonAngularFluxDirection z.1 z.2
  obtain ⟨δ,G,hδ,hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e w
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  let L i := chartSobolevCovectorLinearization hm e (fderiv ℝ (F i)) (w i)
  obtain ⟨C,hC,ρ,hρ,hBound⟩ := exists_finiteCoverAngularFlux_cylHolder_bounds (0 : Y) L G
    (fun i => ((hG i).1 0 (mem_ball_self hδ)).contDiffAt)
    (fun i => (hG i).2.1) (fun i => (hG i).2.2.1)
  obtain ⟨W,hW⟩ := D.exists_angularFluxWeightCLM hsphere hm
  let f : X → Y := finiteCoverAngularFlux (0 : Y) L G
  let g : X → Y := finiteCoverChartMap G
  have hfzero : f 0 = 0 := by
    funext i
    change 0 + L i 0 + G i 0 = 0
    rw [map_zero, (hG i).2.1, add_zero, add_zero]
  refine ⟨⟨fun u => W (f u), fun u => W (g u), min δ ρ, lt_min hδ hρ,
    ‖W‖ * C, mul_nonneg W.opNorm_nonneg hC, ?_, ?_, ?_⟩⟩
  · intro u hu i a b x hx hreal j Jx
    have hu' := (norm_le_pi_norm u i).trans_lt (hu.trans_le (min_le_left _ _))
    have he := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr hu') x hx hreal).2
    have hsrc := (D.good i).2 ((closedBall_subset_closedBall (by linarith only [(D.good i).1])) hx)
    have hz : simonAngularFluxComponent A (D.index i) x (Jx 0) a b = 0 :=
      simonAngularFluxComponent_model_zero hsphere v hv hk (D.index i) hsrc a b
    have hzero : (∑ c, simonAngularFluxWeight A (D.index i) x b c * Jx 0 (w i (a,c))) = 0 := by
      simpa only [simonAngularFluxComponent_eq_sum, w] using hz
    constructor
    · rw [hW (f u) i a b x hx, simonAngularFluxComponent_eq_sum]
      change (∑ c, simonAngularFluxWeight A (D.index i) x b c * _) = _
      rw [← sub_eq_zero]
      rw [← Finset.sum_sub_distrib]
      calc
        _ = -∑ c, simonAngularFluxWeight A (D.index i) x b c * Jx 0 (w i (a,c)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro c _
          have h := (he (a,c)).2
          have hc : f u i (a,c) = L i (u i) (a,c) + G i (u i) (a,c) :=
            congrFun (congrArg (· + G i (u i)) (zero_add (L i (u i)))) (a,c)
          rw [hc, map_add, Complex.add_re]
          change _ * (_ + _) - _ * (Jx j (w i (a,c))) = -(_ * (Jx 0 (w i (a,c))))
          rw [show (chartBesselPointEvalL hm _ x (L i (u i) (a,c))).re =
            fderiv ℝ Jx 0 j (w i (a,c)) from h.1, h.2]
          change _ * (_ + (Jx j (w i (a,c)) - Jx 0 (w i (a,c)) - fderiv ℝ Jx 0 j (w i (a,c)))) -
            _ * (Jx j (w i (a,c))) = -(_ * (Jx 0 (w i (a,c))))
          ring
        _ = 0 := by rw [hzero, neg_zero]
    · rw [hW (g u) i a b x hx, simonAngularFluxComponent_eq_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (simonAngularFluxWeight A (D.index i) x b c * ·) (he (a,c)).2.2
  · intro N α R B hB hSmall u hu
    obtain ⟨_,hsz,hd⟩ := hBound α R B hB (hSmall.trans_le (min_le_right _ _))
    have hzero : cylHolder α R (0 : Point N → X) ≤ ENNReal.ofReal B :=
      (cylHolder_le_of_pointwise α R _ 0 0 (by simp) (by simp)).trans (by simp)
    have hdiff := (hd u 0 B hB hu hzero (by simpa using hu)).2
    have hfull : cylHolder α R (fun p => f (u p)) ≤ ENNReal.ofReal (C * B) := by
      change cylHolder α R (fun p => f (u p) - f 0) ≤ _ at hdiff
      simpa only [hfzero, sub_zero] using hdiff
    exact ⟨(fluxHolder_comp W α R _ hfull).trans_eq (by rw [mul_assoc]),
      (fluxHolder_comp W α R _ (hsz u hu).2.1).trans_eq (by rw [mul_assoc])⟩
  · intro N α R B T hB hSmall hT u z hu hz huz
    have hd := (hBound α R B hB (hSmall.trans_le (min_le_right _ _))).2.2 u z T hT hu hz huz
    simp only [← map_sub]
    exact ⟨(fluxHolder_comp W α R _ hd.2).trans_eq (by rw [mul_assoc]),
      (fluxHolder_comp W α R _ hd.1).trans_eq (by simp only [mul_assoc])⟩

end

end Schauder.Analyticity
