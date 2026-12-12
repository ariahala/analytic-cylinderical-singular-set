import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets
import Mathlib.Data.Nat.Choose.Sum

/-! # Hölder comparison of physical displacements in the moving normal fiber -/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped ContDiff BigOperators

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def sliceParameterAngleL (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    UnitAnnulusSliceParameters B l d n →L[ℝ] Vec l :=
  (snd ℝ B (Vec l)).comp <|
    (fst ℝ (B × Vec l) (ℝ × Vec n)).comp (snd ℝ (Vec d) ((B × Vec l) × ℝ × Vec n))

private theorem norm_sliceParameterAngleL_le_one :
    ‖(sliceParameterAngleL B : UnitAnnulusSliceParameters B l d n →L[ℝ] Vec l)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro e
  rw [one_mul]
  exact (norm_snd_le e.2.1).trans ((norm_fst_le e.2).trans (norm_snd_le e))

private def sliceUnknownNormalL (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) :
    UnitAnnulusSliceUnknowns A i p₀ →L[ℝ] Vec d :=
  let N := sphericalNormalFiber Γ (A.param i p₀)
  N.subtypeL.comp ((snd ℝ (Vec l) N).comp (snd ℝ ℝ (Vec l × N)))

private theorem norm_sliceUnknownNormalL_le_one (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ : Vec l) : ‖sliceUnknownNormalL A i p₀‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact (norm_snd_le z.2).trans (norm_snd_le z)

omit [NormedSpace ℝ B] in
/-- The angular projection of a chart parameter ball is contained in the closed
angular ball of the same or larger radius. -/
theorem unitAnnulusSliceParameters_angle_mem_closedBall
    {e₀ e : UnitAnnulusSliceParameters B l d n} {s r : ℝ}
    (he : e ∈ ball e₀ s) (hsr : s ≤ r) :
    e.2.1.2 ∈ closedBall e₀.2.1.2 r := by
  change dist e.2.1.2 e₀.2.1.2 ≤ r
  have hproj : dist e.2.1.2 e₀.2.1.2 ≤ dist e e₀ := by
    simp only [Prod.dist_eq]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  exact hproj.trans ((mem_ball.mp he).le.trans hsr)

private theorem exists_compact_normalTransport_jetBound (A : LinkAtlas l Γ)
    (i : Fin A.count) (p₀ : Vec l) {U : Set (Vec l)} (hU : IsOpen U)
    (hT : ContDiffOn ℝ ∞ (unitAnnulusBaseNormalCoordinates A i p₀) U)
    {r : ℝ} (hrU : closedBall p₀ r ⊆ U) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ m, ∀ p ∈ closedBall p₀ r,
      ‖iteratedFDeriv ℝ j (unitAnnulusBaseNormalCoordinates A i p₀) p‖ ≤ M := by
  classical
  have hJ (j : Fin (m + 1)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ closedBall p₀ r,
        ‖iteratedFDeriv ℝ j.val (unitAnnulusBaseNormalCoordinates A i p₀) p‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ r).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ j.val (unitAnnulusBaseNormalCoordinates A i p₀))
      (fun p hp => ((hT.contDiffAt (hU.mem_nhds (hrU hp))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt)
    exact ⟨max 0 M, le_max_left _ _, fun p hp => (hM p hp).trans (le_max_right _ _)⟩
  choose M hM hbound using hJ
  refine ⟨∑ j, M j, Finset.sum_nonneg (fun j _ => hM j), ?_⟩
  intro j hj p hp
  let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hbound k p hp).trans (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ k))

/-- Moving the reference angle transports the two chart normal components by the
same smooth family of linear maps. Their physical difference inherits the spatial
Hölder rate, with a constant chosen from the chart geometry and derivative order
before the two root maps and the parameter ball are chosen. -/
theorem exists_unitAnnulusNormalDisplacementHolderBound (A : LinkAtlas l Γ)
    (i : Fin A.count) (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hp₀ : p₀ ∈ (A.param i).source) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (e₀ : E) (s : ℝ) (z₀ z₁ : E → X) (γ D : ℝ),
        (∀ e ∈ ball e₀ s, e.2.1.2 ∈ closedBall p₀ r) →
        0 ≤ γ → γ ≤ 1 → 0 ≤ D → ContDiffOn ℝ ∞ z₀ (ball e₀ s) →
        ContDiffOn ℝ ∞ z₁ (ball e₀ s) →
        HorizontalHolderBound (ball e₀ s) (z₁ - z₀) (N + 1) γ D →
        let ν (z : E → X) (e : E) :=
          unitAnnulusBaseNormalCoordinates A i p₀ e.2.1.2 (z e).2.2.val
        ContDiffOn ℝ ∞ (ν z₀) (ball e₀ s) ∧ ContDiffOn ℝ ∞ (ν z₁) (ball e₀ s) ∧
          HorizontalHolderBound (ball e₀ s) (ν z₁ - ν z₀) N γ (C * D) := by
  classical
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let : ContinuousSMul ℝ (B × Vec l) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ ((B × Vec l) × ℝ × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (UnitAnnulusSliceParameters B l d n) := Prod.continuousSMul
  let P : E →L[ℝ] Vec l := sliceParameterAngleL B
  let Q : X →L[ℝ] Vec d := sliceUnknownNormalL A i p₀
  let T := unitAnnulusBaseNormalCoordinates A i p₀
  let F := T ∘ P
  have hP : ‖P‖ ≤ 1 := norm_sliceParameterAngleL_le_one
  have hQ : ‖Q‖ ≤ 1 := norm_sliceUnknownNormalL_le_one A i p₀
  obtain ⟨U, hU, hp₀U, _, hT, _⟩ := exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp₀U)
  refine ⟨r, hr, ?_⟩
  intro N
  obtain ⟨M, hM, hMJ⟩ := exists_compact_normalTransport_jetBound A i p₀ hU hT hrU (N + 1)
  let K : ℝ := (2 : ℝ) ^ (N + 1) * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * K, by positivity, ?_⟩
  intro e₀ s z₀ z₁ γ D hAngle hγ hγ₁ hD hz₀ hz₁ hzJ ν
  let S := ball e₀ s
  have hS : IsOpen S := isOpen_ball
  have hmaps : MapsTo P S U := fun _ he => hrU (hAngle _ he)
  have hF : ContDiffOn ℝ ∞ F S := hT.comp P.contDiff.contDiffOn hmaps
  have hFJ (j : ℕ) (hj : j ≤ N + 1) (e : E) (he : e ∈ S) :
      ‖iteratedFDeriv ℝ j F e‖ ≤ M := by
    have hpre := hU.preimage P.continuous
    have hpreMem : e ∈ P ⁻¹' U := hmaps he
    have hfJ := P.iteratedFDerivWithin_comp_right hT hU.uniqueDiffOn hpre.uniqueDiffOn
      (i := j) (x := e) (hmaps he) (by simp)
    rw [iteratedFDerivWithin_of_isOpen _ hpre hpreMem,
      iteratedFDerivWithin_of_isOpen _ hU (hmaps he)] at hfJ
    change ‖iteratedFDeriv ℝ j (T ∘ P) e‖ ≤ _
    rw [hfJ]
    have hprod : (∏ _ : Fin j, ‖P‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg P) (fun _ _ => hP)
    exact (((iteratedFDeriv ℝ j T (P e)).norm_compContinuousLinearMap_le (fun _ => P)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)).trans (hMJ j hj _ (hAngle e he))
  have hnormal (z : E → X) (hz : ContDiffOn ℝ ∞ z S) : ContDiffOn ℝ ∞ (ν z) S :=
    hF.clm_apply (Q.contDiff.comp_contDiffOn hz)
  refine ⟨hnormal z₀ hz₀, hnormal z₁ hz₁, ?_⟩
  let v := Q ∘ (z₁ - z₀)
  have hν : ν z₁ - ν z₀ = fun e => F e (v e) := by
    funext e
    change F e (Q (z₁ e)) - F e (Q (z₀ e)) = F e (Q (z₁ e - z₀ e))
    rw [map_sub, map_sub]
  have hz : ContDiffOn ℝ ∞ (z₁ - z₀) S := hz₁.sub hz₀
  have hv : ContDiffOn ℝ ∞ v S := Q.contDiff.comp_contDiffOn hz
  have hvJ (j : ℕ) (hj : j ≤ N + 1) (e : E) (he : e ∈ S) :
      ‖iteratedFDeriv ℝ j v e‖ ≤ D := by
    have hcomp := Q.norm_iteratedFDeriv_comp_left (n := j) (hz.contDiffAt (hS.mem_nhds he)) (by simp)
    have hnorm : ‖Q‖ * ‖iteratedFDeriv ℝ j (z₁ - z₀) e‖ ≤ ‖iteratedFDeriv ℝ j (z₁ - z₀) e‖ :=
      mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ j (z₁ - z₀) e)) hQ
    exact (hcomp.trans hnorm).trans (hzJ.1 j hj e he)
  have hνJ (j : ℕ) (hj : j ≤ N + 1) (e : E) (he : e ∈ S) :
      ‖iteratedFDeriv ℝ j (fun e => F e (v e)) e‖ ≤ K * D := by
    have h := norm_iteratedFDerivWithin_clm_apply hF hv hS.uniqueDiffOn he (n := j) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hS he] at h
    calc
      _ ≤ ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) *
            ‖iteratedFDeriv ℝ q F e‖ * ‖iteratedFDeriv ℝ (j - q) v e‖ := h
      _ ≤ ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) * (M * D) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hFJ q (hq'.trans hj) e he) (hvJ (j - q) (by omega) e he)
            (norm_nonneg _) hM) (Nat.cast_nonneg _)
      _ = (2 : ℝ)^j * (M * D) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
      _ ≤ K * D := by
        rw [show K * D = (2 : ℝ)^(N + 1) * (M * D) by dsimp [K]; ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hM hD)
  rw [hν, mul_assoc]
  exact horizontalHolderBound_of_succ (convex_ball _ _)
    (fun _ he => (hF.clm_apply hv).contDiffAt (hS.mem_nhds he)) (mul_nonneg hK hD) hγ hγ₁ hνJ

end

end Schauder.Analyticity
