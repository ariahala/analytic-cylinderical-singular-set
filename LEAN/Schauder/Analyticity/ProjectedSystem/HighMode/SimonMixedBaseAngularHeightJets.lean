import Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevNormalChartJets
import Schauder.Estimates.FixedDomain.Minimal.MinimalRadialProduct

/-! # Closed-core coordinates and mixed Hölder bounds for the weighted base-angular height jet -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal SchwartzMap Topology

noncomputable section

variable {l d n s k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private norm_le_of_cylHolder_le cylHolder_snd_le_of_L2_pair
  from Schauder.Analyticity.Deduction.SpineTraces.HighModeTraceSobolevRecovery

/-- A bound for the Hilbert sum of the first-order recovered angular jet. -/
def mixedHeightSobolevRecoveryConstant (A : LinkAtlas l Γ) (s : ℕ) : ℝ≥0 :=
  (Real.sqrt (Fintype.card (LinkJetIndex A (s+1)) : ℝ)).toNNReal

private theorem norm_le_of_lower_covariantFirst
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : LinkSobolev A (s+1)) :
    ‖v‖ ≤ (mixedHeightSobolevRecoveryConstant A s : ℝ) *
      (‖lowerLinkSobolevCLM A (show s ≤ s+1 by omega) v‖ +
        ‖linkTensorDerivativeCLM A hsphere 1 s v‖) := by
  let L := lowerLinkSobolevCLM A (show s ≤ s+1 by omega)
  let T := linkTensorDerivativeCLM A hsphere 1 s
  let B := ‖L v‖ + ‖T v‖
  have hB : 0 ≤ B := add_nonneg (norm_nonneg (L v)) (norm_nonneg (T v))
  have hCoord (t : LinkJetIndex A (s+1)) : ‖v.val t‖ ≤ B := by
    rcases t with ⟨⟨j,hj⟩,i,a⟩
    by_cases hjlow : j ≤ s
    · let t₀ : LinkJetIndex A s := ⟨⟨j,by omega⟩,i,a⟩
      have h := PiLp.norm_apply_le (L v).val t₀
      change ‖v.val ⟨⟨j,hj⟩,i,a⟩‖ ≤ ‖L v‖ at h
      exact h.trans (le_add_of_nonneg_right (norm_nonneg (T v)))
    · obtain ⟨j',rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      let t₁ : LinkTensorJetIndex A 1 s := ⟨⟨j',by omega⟩,i,a⟩
      have h := PiLp.norm_apply_le (T v).val t₁
      change ‖v.val ⟨⟨1+j',hj⟩,i,a⟩‖ ≤ ‖T v‖ at h
      exact h.trans (le_add_of_nonneg_left (norm_nonneg (L v)))
  change ‖v‖ ≤ (mixedHeightSobolevRecoveryConstant A s : ℝ) * B
  rw [mixedHeightSobolevRecoveryConstant, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  calc
    ‖v‖ = Real.sqrt (∑ t : LinkJetIndex A (s+1), ‖v.val t‖^2) := PiLp.norm_eq_of_L2 v.val
    _ ≤ Real.sqrt (∑ _t : LinkJetIndex A (s+1), B^2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ => (sq_le_sq₀ (norm_nonneg _) hB).mpr (hCoord t))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

private theorem cylHolder_of_lower_covariantFirst
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {α B₀ B₁ : ℝ≥0} {R : ℝ} {G : Point n → LinkSobolev A (s+1)}
    (h₀ : cylHolder α R (lowerLinkSobolevCLM A (show s ≤ s+1 by omega) ∘ G) ≤ (B₀ : ℝ≥0∞))
    (h₁ : cylHolder α R (linkTensorDerivativeCLM A hsphere 1 s ∘ G) ≤ (B₁ : ℝ≥0∞)) :
    let C := mixedHeightSobolevRecoveryConstant A s * (B₀+B₁)
    cylHolder α R G ≤ ((C+C : ℝ≥0) : ℝ≥0∞) := by
  let L := lowerLinkSobolevCLM A (show s ≤ s+1 by omega)
  let T := linkTensorDerivativeCLM A hsphere 1 s
  let K := mixedHeightSobolevRecoveryConstant A s
  let C := K * (B₀+B₁)
  change cylHolder α R G ≤ ((C+C : ℝ≥0) : ℝ≥0∞)
  refine cylHolder_le_of_pointwise α R G C C ?_ ?_
  · intro p hp
    exact (norm_le_of_lower_covariantFirst hsphere (G p)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (norm_le_of_cylHolder_le h₀ hp) (norm_le_of_cylHolder_le h₁ hp)) K.coe_nonneg)
  · intro p hp q hq
    have hL : ‖L (G p) - L (G q)‖ ≤ (B₀ : ℝ) * jointDist p q ^ (α : ℝ) :=
      norm_sub_of_cylHolder_le h₀ hp hq
    have hT : ‖T (G p) - T (G q)‖ ≤ (B₁ : ℝ) * jointDist p q ^ (α : ℝ) :=
      norm_sub_of_cylHolder_le h₁ hp hq
    calc
      ‖G p-G q‖ ≤ (K : ℝ) * (‖L (G p-G q)‖ + ‖T (G p-G q)‖) :=
        norm_le_of_lower_covariantFirst hsphere (G p-G q)
      _ ≤ (K : ℝ) * ((B₀ : ℝ) * jointDist p q ^ (α : ℝ) +
          (B₁ : ℝ) * jointDist p q ^ (α : ℝ)) := by
        simp only [map_sub]
        exact mul_le_mul_of_nonneg_left (add_le_add hL hT) K.coe_nonneg
      _ = _ := by
        simp only [C, NNReal.coe_mul, NNReal.coe_add]
        ring

/-- Recover one angular Sobolev order for each radius-weighted base derivative
of the divided height. The geometric mixed block supplies its covariant
derivative and the product rule recovers its lower-order value. -/
theorem cylHolder_weightedBaseHeight_le_of_cylMinimalXOn
    (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ) (α : ℝ≥0) (R : ℝ) {B : ℝ≥0}
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    {G : Point n → Fin (n+1) → LinkSobolev A (s+1)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞))
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
    (hLow : ∀ p ∈ cylinder n R, ∀ j,
      lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
        rCylGradient (fun q => q.1⁻¹ • zH q) p j)
    (hMixed : ∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j))
    (j : Fin (n+1)) :
    let C := mixedHeightSobolevRecoveryConstant A s * ((B+B)+B)
    cylHolder α R (fun p => G p j) ≤ ((C+C : ℝ≥0) : ℝ≥0∞) := by
  let E := LinkSobolev A s
  let I := Fin (n+1)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : I => E)) := PiLp.normedSpace 2 ℝ _
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : I => LinkTensorSobolev A 1 s)) :=
    PiLp.normedSpace 2 ℝ _
  let q := fun p : Point n => p.1⁻¹ • zH p
  obtain ⟨hQ,hG,hH,_,_,_,_,_⟩ := cylMinimalXOn_summands_le A k α R hX
  let P : PiLp 2 (fun _ : I => E) →L[ℝ] E := PiLp.proj 2 _ j
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
    simpa only [P, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x j
  have hg : cylHolder α R (fun p => dirDeriv (coordDir n j) zH p) ≤ (B : ℝ≥0∞) :=
    (cylHolder_comp_contraction_le P hP α R (cylGradient zH)).trans
      ((cylHolder_fst_le α R (cylGradient zH) U).trans hG)
  let Q : PiLp 2 (fun _ : I => LinkTensorSobolev A 1 s) →L[ℝ] LinkTensorSobolev A 1 s :=
    PiLp.proj 2 _ j
  have hQ' : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x => by
    simpa only [Q, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x j
  have hM : cylHolder α R (fun p => M p j) ≤ (B : ℝ≥0∞) :=
    (cylHolder_comp_contraction_le Q hQ' α R M).trans
      ((cylHolder_fst_le α R M (fun p => WithLp.toLp 2 (M p,H p))).trans
        ((cylHolder_snd_le_of_L2_pair α R (weightedHessian zH)
          (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p,H p)))).trans hH))
  have hprod : EqOn zH (fun p => p.1 • q p) (cylinder n R) :=
    fun p hp => (smul_inv_smul₀ hp.1.1.ne' (zH p)).symm
  have hlo (p : Point n) (hp : p ∈ cylinder n R) :
      lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
        dirDeriv (coordDir n j) zH p - (if j = 0 then q p else 0) := by
    have he := congrArg (fun x : PiLp 2 (fun _ : I => E) => x j)
      (cylinder_jets_eq_of_radial_smul (isOpen_Ioo.prod isOpen_ball) hq hprod hp).1
    change dirDeriv (coordDir n j) zH p = (rCylGradient q p + radialArrayCLM n E (q p)) j at he
    have he' : dirDeriv (coordDir n j) zH p = rCylGradient q p j +
        (if j = 0 then q p else 0) := by
      simpa only [PiLp.add_apply, radialArrayCLM_apply] using he
    rw [hLow p hp j, he', add_sub_cancel_right]
  apply cylHolder_of_lower_covariantFirst hsphere (B₀ := B+B) (B₁ := B)
  · change cylHolder α R (fun p => lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j)) ≤ _
    rw [cylHolder_congr α R hlo, ENNReal.coe_add]
    by_cases h : j = 0
    · simp only [h, ite_true, sub_eq_add_neg] at ⊢
      have hg' : cylHolder α R (fun p => dirDeriv (coordDir n 0) zH p) ≤ (B : ℝ≥0∞) := h ▸ hg
      change cylHolder α R (fun p => dirDeriv (coordDir n 0) zH p + -q p) ≤ _
      have hn : cylHolder α R (fun p => -q p) = cylHolder α R q := by
        have he (x y : E) : -x - -y = -(x-y) := by abel
        simp only [cylHolder, cylSup, he, norm_neg]
      exact (cylHolder_add_le α R _ _).trans (add_le_add hg' (hn.trans_le hQ))
    · simp only [h, ite_false, sub_zero]
      exact hg.trans le_self_add
  · exact (cylHolder_congr α R (fun p hp => (hMixed p hp j).symm)).trans_le hM

/-- One angular derivative of a smooth normal field, in actual normal
coordinates on every closed chart core, costs one Sobolev order. -/
theorem AnnularChartCover.exists_normalMixedAngularChartArrayCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ)) :
    ∃ T : LinkSobolev A (s+1) →L[ℝ] (Fin D.count → Fin l → Fin d → H^{(s : ℝ)}(Vec l)),
      ∀ (u : SmoothNormalSection A) (i : Fin D.count) (j : Fin l) (a : Fin d)
        (x : Vec l), x ∈ closedBall (D.center i) (D.radius i) →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x (T (smoothLinkSobolev A hsphere (s+1) u) i j a) =
          ((((sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection
            (fderiv ℝ (fun y => (u.val (A.param (D.index i) y)).val) x
              (EuclideanSpace.single j 1))) a : ℝ) : ℂ) := by
  obtain ⟨_, χ, _, _, hχ⟩ := D.exists_holderApproximationCover
  let ψ (i : Fin D.count) : 𝓢(Vec l, ℂ) :=
    ((hχ i).2.2.2.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hχ i).1)
  have hψ (i : Fin D.count) : tsupport (ψ i) ⊆ closedBall (D.center i) (2 * D.radius i) := by
    have heq : Function.support (fun x => (χ i x : ℂ)) = Function.support (χ i) := by
      ext x
      exact not_congr Complex.ofReal_eq_zero
    change closure (Function.support (fun x => (χ i x : ℂ))) ⊆ _
    rw [heq]
    exact ((hχ i).2.2.2.2.2).trans ball_subset_closedBall
  have hPlateau (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ∀ᶠ y in 𝓝 x, ψ i y = 1 := by
    filter_upwards [(hχ i).2.2.2.1 x hx] with y hy
    change (χ i y : ℂ) = 1
    rw [hy, Complex.ofReal_one]
  choose T hT using fun i (j : Fin l) (a : Fin d) =>
    exists_dividedChartHeightNormalDirectionCLM hsphere (D.index i) (EuclideanSpace.single j 1) hs
      (isCompact_closedBall _ _) (D.good i).2 (ψ i) (hψ i) (EuclideanSpace.proj a)
  refine ⟨ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    ContinuousLinearMap.pi (T i j))), fun u i j a x hx => ?_⟩
  simp only [ContinuousLinearMap.pi_apply]
  simpa only [inv_one, one_smul, PiLp.proj_apply] using hT i j a u 1 x (hPlateau i x hx)

/-- Each local chart array inherits the mixed Hölder bound from its bounded
normal differential and the radius-weighted cylinder derivative. -/
theorem cylHolder_weightedMixedChart_le_of_cylMinimalXOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (T : LinkSobolev A (s+1) →L[ℝ] F)
    (k : ℕ) (α : ℝ≥0) (R : ℝ) {B : ℝ≥0}
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    {G : Point n → Fin (n+1) → LinkSobolev A (s+1)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞))
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
    (hLow : ∀ p ∈ cylinder n R, ∀ j,
      lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
        rCylGradient (fun q => q.1⁻¹ • zH q) p j)
    (hMixed : ∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j))
    (j : Fin (n+1)) :
    let C := mixedHeightSobolevRecoveryConstant A s * ((B+B)+B)
    cylHolder α R (fun p => T (G p j)) ≤ (‖T‖₊ : ℝ≥0∞) * ((C+C : ℝ≥0) : ℝ≥0∞) := by
  intro C
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R (fun p => G p j)).trans ?_
  gcongr
  exact cylHolder_weightedBaseHeight_le_of_cylMinimalXOn hsphere k α R hX hq hLow hMixed j

end
end Schauder.Analyticity
