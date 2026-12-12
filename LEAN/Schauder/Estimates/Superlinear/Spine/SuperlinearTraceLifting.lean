import Schauder.SuperlinearEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralWeights
import Schauder.Estimates.Translation.Trace.TraceMollifierWeightedJets
import Schauder.Estimates.Translation.Trace.TraceMollifierSmooth

/-! The trace lifting for the positive angular operator. -/

namespace Schauder

open Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normalizedSuperlinearBase_eq_sum (k : ℕ) (q : Point n → E) (p : Point n) :
    normalizedSuperlinearBase k q p =
      (((k : ℝ) + 1) • (p.1 • dirDeriv (coordDir n 0) q p)) +
        ∑ i : Fin (n + 1), p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n i) q) p := by
  rw [Fin.sum_univ_succ, normalizedSuperlinearBase, smul_add, Finset.smul_sum, mul_smul]
  simp only [coordDir, Fin.cases_zero, Fin.cases_succ]
  abel

/-- Quantitative cancellation of the normalized differential operator on the
smoothed spine forcing. The same constants work in all complete normed targets. -/
theorem exists_normalizedSuperlinearBase_traceMollify_bounds (k n : ℕ) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E}, HolderWith H α F →
    let T := normalizedSuperlinearBase k (traceMollify (standardTraceBump n) F)
    (∀ p ∈ cylinder n 1, ‖T p‖ ≤ (C : ℝ) * H * p.1 ^ (α : ℝ)) ∧
    (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
      ‖T p - T q‖ ≤ (C : ℝ) * H * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨A, B, hAB⟩ := exists_traceMollify_weighted_coordinate_bounds n
  let K : ℝ≥0 := k + 1
  refine ⟨K * A 0 + ∑ i, B i i, ?_⟩
  intro E _ _ _ H α hα F hF T
  obtain ⟨hA, hA', hB, hB'⟩ := hAB hα hF
  let S := traceMollify (standardTraceBump n) F
  let J₁ (p : Point n) := p.1 • dirDeriv (coordDir n 0) S p
  let J₂ (i : Fin (n + 1)) (p : Point n) :=
    p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n i) S) p
  have hT (p : Point n) : T p = (K : ℝ) • J₁ p + ∑ i, J₂ i p := by
    simpa only [K, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast] using
      normalizedSuperlinearBase_eq_sum k S p
  have hnorm (u : E) (v : Fin (n + 1) → E) (t : ℝ)
      (hu : ‖u‖ ≤ (A 0 : ℝ) * (H * t))
      (hv : ∀ i, ‖v i‖ ≤ (B i i : ℝ) * (H * t)) :
      ‖(K : ℝ) • u + ∑ i, v i‖ ≤ ((K * A 0 + ∑ i, B i i : ℝ≥0) : ℝ) * H * t := by
    calc
      _ ≤ ‖(K : ℝ) • u‖ + ‖∑ i, v i‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ((A 0 : ℝ) * (H * t)) + ∑ i, (B i i : ℝ) * (H * t) := by
        rw [norm_smul, Real.norm_of_nonneg K.coe_nonneg]
        exact add_le_add (mul_le_mul_of_nonneg_left hu K.coe_nonneg)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hv i)))
      _ = _ := by push_cast; rw [← Finset.sum_mul]; ring
  constructor
  · intro p hp
    rw [hT p]
    exact hnorm (J₁ p) (fun i => J₂ i p) _ (hA 0 p hp) (fun i => hB i i p hp)
  · intro p hp q hq
    rw [hT p, hT q, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    exact hnorm (J₁ p - J₁ q) (fun i => J₂ i p - J₂ i q) _
      (hA' 0 p q hp hq) (fun i => hB' i i p q hp hq)

private theorem dirDeriv_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (v : Point n) {q : Point n → E} {p : Point n}
    (hq : DifferentiableAt ℝ q p) :
    dirDeriv v (A ∘ q) p = A (dirDeriv v q p) := by
  simp only [dirDeriv, A.fderiv_comp_left hq, ContinuousLinearMap.comp_apply]

/-- A bounded target map commutes with the normalized base derivatives. -/
theorem normalizedSuperlinearBase_comp_clm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : E →L[ℝ] F) (k : ℕ) {q : Point n → E} {p : Point n}
    (hq : ContDiffAt ℝ 2 q p) :
    normalizedSuperlinearBase k (A ∘ q) p = A (normalizedSuperlinearBase k q p) := by
  have hD (v w : Point n) :
      dirDeriv v (dirDeriv w (A ∘ q)) p = A (dirDeriv v (dirDeriv w q) p) := by
    have hdiff := hq.eventually (by norm_num)
    have heq : dirDeriv w (A ∘ q) =ᶠ[nhds p] A ∘ dirDeriv w q :=
      hdiff.mono (fun x hx => dirDeriv_comp_clm A w (hx.differentiableAt (by simp)))
    have hp : DifferentiableAt ℝ (dirDeriv w q) p := by
      exact ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by simp)
    change fderiv ℝ (dirDeriv w (A ∘ q)) p v = _
    rw [heq.fderiv_eq]
    exact dirDeriv_comp_clm A v hp
  rw [normalizedSuperlinearBase_eq_sum, normalizedSuperlinearBase_eq_sum, map_add, map_smul,
    map_smul, map_sum, dirDeriv_comp_clm A _ (hq.differentiableAt (by norm_num))]
  simp only [map_smul, hD]

theorem dirDeriv_sub_of_differentiableAt (v : Point n) {q z : Point n → E} {p : Point n}
    (hq : DifferentiableAt ℝ q p) (hz : DifferentiableAt ℝ z p) :
    dirDeriv v (q - z) p = dirDeriv v q p - dirDeriv v z p := by
  simp only [dirDeriv, fderiv_sub hq hz, ContinuousLinearMap.sub_apply]

theorem dirDeriv_dirDeriv_sub_of_contDiffAt (v w : Point n) {q z : Point n → E} {p : Point n}
    (hq : ContDiffAt ℝ 2 q p) (hz : ContDiffAt ℝ 2 z p) :
    dirDeriv v (dirDeriv w (q - z)) p =
      dirDeriv v (dirDeriv w q) p - dirDeriv v (dirDeriv w z) p := by
  have he : dirDeriv w (q - z) =ᶠ[nhds p] dirDeriv w q - dirDeriv w z :=
    ((hq.eventually (by norm_num)).and (hz.eventually (by norm_num))).mono
      (fun _ h => dirDeriv_sub_of_differentiableAt w
        (h.1.differentiableAt (by norm_num)) (h.2.differentiableAt (by norm_num)))
  have hq' : DifferentiableAt ℝ (dirDeriv w q) p :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hz' : DifferentiableAt ℝ (dirDeriv w z) p :=
    ((hz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  calc
    dirDeriv v (dirDeriv w (q - z)) p = dirDeriv v (dirDeriv w q - dirDeriv w z) p := by
      change fderiv ℝ (dirDeriv w (q - z)) p v =
        fderiv ℝ (dirDeriv w q - dirDeriv w z) p v
      exact congrArg (fun L : Point n →L[ℝ] E => L v) he.fderiv_eq
    _ = _ := dirDeriv_sub_of_differentiableAt v hq' hz'

/-- Subtracting two smooth sections commutes with the normalized base operator. -/
theorem normalizedSuperlinearBase_sub (k : ℕ) {q z : Point n → E} {p : Point n}
    (hq : ContDiffAt ℝ 2 q p) (hz : ContDiffAt ℝ 2 z p) :
    normalizedSuperlinearBase k (q - z) p =
      normalizedSuperlinearBase k q p - normalizedSuperlinearBase k z p := by
  simp only [normalizedSuperlinearBase_eq_sum, dirDeriv_sub_of_differentiableAt _
    (hq.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)),
    dirDeriv_dirDeriv_sub_of_contDiffAt _ _ hq hz, smul_sub, Finset.sum_sub_distrib, add_sub_add_comm]

private theorem norm_sub_add_sub_le (u v w u' v' w' : E) :
    ‖u - v + w - (u' - v' + w')‖ ≤ ‖u - u'‖ + ‖v - v'‖ + ‖w - w'‖ := by
  rw [add_sub_add_comm, sub_sub_sub_comm]
  exact (norm_add_le (u - u' - (v - v')) (w - w')).trans
    (add_le_add_left (norm_sub_le (u - u') (v - v')) _)

set_option maxHeartbeats 800000 in
/-- The forcing trace can be subtracted by an inverse angular lift. Its
remainder has Hölder increments and vanishes to order α at the spine. -/
theorem exists_superlinear_spectral_trace_lift (k n : ℕ) {gap : ℝ} (hgap : 0 < gap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
      {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
      {f : Point n → CountableAngularModes} (hf : cylHolder α 1 f < ⊤),
    let M := (cylHolder α 1 f).toReal
    let Ainv := superlinearAngularInverse hgap eigen heigen
    ∃ G : Vec n → CountableAngularModes,
      let S := traceMollify (standardTraceBump n) G
      let qLift := fun p => -Ainv (S p)
      let g := fun p => f p - S p + Ainv (normalizedSuperlinearBase k S p)
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
      HolderWith (cylHolder α 1 f).toNNReal α G ∧
      (∀ p ∈ cylinder n 1, ‖S p‖ ≤ 2 * M) ∧
      (∀ p q, ‖S p - S q‖ ≤ M * jointDist p q ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ‖S p - G p.2‖ ≤ M * p.1 ^ (α : ℝ)) ∧
      ContDiffOn ℝ 2 qLift (cylinder n 1) ∧
      (∀ p i, (eigen i : ℂ) * qLift p i = -(S p) i) ∧
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k qLift p + S p = f p - g p) ∧
      (∀ p ∈ cylinder n 1, ‖qLift p‖ ≤ 2 * gap⁻¹ * M) ∧
      (∀ p ∈ cylinder n 1, ‖qLift p + Ainv (G p.2)‖ ≤ gap⁻¹ * M * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ‖g p‖ ≤ C * M * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
        ‖g p - g q‖ ≤ C * M * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_normalizedSuperlinearBase_traceMollify_bounds k n
  refine ⟨2 + gap⁻¹ * B, by positivity, ?_⟩
  intro eigen heigen α hα hα₁ f hf M
  let Ainv := superlinearAngularInverse hgap eigen heigen
  have hAinv (z : CountableAngularModes) : ‖Ainv z‖ ≤ gap⁻¹ * ‖z‖ :=
    (Ainv.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (norm_superlinearAngularInverse_le hgap eigen heigen) (norm_nonneg z))
  change ∃ G : Vec n → CountableAngularModes, _
  obtain ⟨G, htrace, hGnorm, hGholder, hSholder, hSapprox, _, hres⟩ :=
    exists_regularized_forcing_trace hα hα₁ hf
  let S := traceMollify (standardTraceBump n) G
  let T := normalizedSuperlinearBase k S
  let qLift := fun p => -Ainv (S p)
  let g := fun p => f p - S p + Ainv (T p)
  let N := -(Ainv.restrictScalars ℝ)
  have hN : N ∘ S = qLift := rfl
  have hS : ContDiffOn ℝ 2 S (cylinder n 1) := by
    exact ((traceMollify_contDiffOn (standardTraceBump n) le_rfl
      (hGholder.continuous hα)).of_le (by simp)).mono (Set.prod_mono_right (subset_univ _))
  have hspan (p : Point n) (hp : p ∈ cylinder n 1) : ContDiffAt ℝ 2 S p :=
    hS.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hp)
  have hqL : ContDiffOn ℝ 2 qLift (cylinder n 1) := by
    rw [← hN]
    exact N.contDiff.comp_contDiffOn hS
  obtain ⟨hT, hT'⟩ := hB hα hGholder
  have hTp (p : Point n) (hp : p ∈ cylinder n 1) : ‖T p‖ ≤ B * M * p.1 ^ (α : ℝ) := by
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using hT p hp
  have hTi (p q : Point n) (hp : p ∈ cylinder n 1) (hq : q ∈ cylinder n 1) :
      ‖T p - T q‖ ≤ B * M * jointDist p q ^ (α : ℝ) := by
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using hT' p hp q hq
  have hSp (p : Point n) (hp : p ∈ cylinder n 1) : ‖S p‖ ≤ 2 * M := by
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hr : p.1 ^ (α : ℝ) ≤ 1 :=
      Real.rpow_le_one hp.1.1.le hp.1.2.le α.coe_nonneg
    calc
      ‖S p‖ ≤ ‖S p - G p.2‖ + ‖G p.2‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S p - G p.2) (G p.2)
      _ ≤ M * p.1 ^ (α : ℝ) + M := add_le_add (hSapprox p.1 hp.1.1.le p.2) (hGnorm p.2)
      _ ≤ 2 * M := by linarith only [mul_le_mul_of_nonneg_left hr hM]
  refine ⟨G, htrace, hGholder, hSp, hSholder,
    (fun p hp => hSapprox p.1 hp.1.1.le p.2), hqL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p i
    exact ((superlinearAngularInverse_eq_iff hgap eigen heigen).mp
      (map_neg Ainv (S p)) i).symm
  · intro p hp
    change normalizedSuperlinearBase k qLift p + S p = f p - g p
    rw [← hN, normalizedSuperlinearBase_comp_clm N k (hspan p hp)]
    change -Ainv (T p) + S p = f p - (f p - S p + Ainv (T p))
    abel
  · intro p hp
    change ‖-Ainv (S p)‖ ≤ _
    rw [norm_neg]
    calc
      _ ≤ gap⁻¹ * ‖S p‖ := hAinv _
      _ ≤ gap⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left (hSp p hp) (by positivity)
      _ = _ := by ring
  · intro p hp
    change ‖-Ainv (S p) + Ainv (G p.2)‖ ≤ _
    rw [← map_neg, ← map_add, neg_add_eq_sub]
    have he : Ainv (G p.2 - S p) = -Ainv (S p - G p.2) := by
      rw [← map_neg, neg_sub]
    rw [he, norm_neg]
    calc
      _ ≤ gap⁻¹ * ‖S p - G p.2‖ := hAinv _
      _ ≤ gap⁻¹ * (M * p.1 ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hSapprox p.1 hp.1.1.le p.2) (by positivity)
      _ = _ := by ring
  · intro p hp
    change ‖f p - S p + Ainv (T p)‖ ≤ _
    calc
      _ ≤ ‖f p - S p‖ + ‖Ainv (T p)‖ := norm_add_le _ _
      _ ≤ 2 * M * p.1 ^ (α : ℝ) + gap⁻¹ * (B * M * p.1 ^ (α : ℝ)) :=
        add_le_add (hres p hp) ((hAinv _).trans (mul_le_mul_of_nonneg_left (hTp p hp) (by positivity)))
      _ = _ := by ring
  · intro p hp q hq
    change ‖f p - S p + Ainv (T p) - (f q - S q + Ainv (T q))‖ ≤ _
    have hnorm := norm_sub_add_sub_le (f p) (S p) (Ainv (T p)) (f q) (S q) (Ainv (T q))
    rw [← map_sub] at hnorm
    calc
      _ ≤ (‖f p - f q‖ + ‖S p - S q‖) + ‖Ainv (T p - T q)‖ :=
        hnorm
      _ ≤ (M * jointDist p q ^ (α : ℝ) + M * jointDist p q ^ (α : ℝ)) +
          gap⁻¹ * (B * M * jointDist p q ^ (α : ℝ)) :=
        add_le_add (add_le_add (norm_sub_le_cylHolder_mul hα hα₁ hf hp hq) (hSholder p q))
          ((hAinv _).trans (mul_le_mul_of_nonneg_left (hTi p q hp hq) (by positivity)))
      _ = _ := by ring

end

end Schauder
