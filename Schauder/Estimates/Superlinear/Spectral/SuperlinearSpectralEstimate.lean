import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralLiftComponents

/-! General-source weighted Schauder estimates on the positive angular spectrum. -/

namespace Schauder

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

/-- A radial error bound to a continuous trace yields the joint limit at the spine. -/
theorem has_spine_value_of_radial_error {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {R t C : ℝ} (ht : 0 < t) {H : Point n → E} {v : Vec n → E} {y : Vec n}
    (hv : ContinuousAt v y)
    (hH : ∀ p ∈ cylinder n R, ‖H p - v p.2‖ ≤ C * p.1 ^ t) :
    has_spine_value R H y (v y) := by
  let F := 𝓝[cylinder n R] ((0, y) : Point n)
  have hfst : Tendsto (Prod.fst : Point n → ℝ) F (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (Prod.snd : Point n → Vec n) F (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun p : Point n => p.1 ^ t) F (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ t) 0 :=
      (Real.continuous_rpow_const ht.le).continuousAt
    change Tendsto ((fun r : ℝ => r ^ t) ∘ (Prod.fst : Point n → ℝ)) F (𝓝 0)
    simpa only [Real.zero_rpow ht.ne'] using hc.tendsto.comp hfst
  have hbound : Tendsto (fun p : Point n => C * p.1 ^ t) F (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  have hn : Tendsto (fun p : Point n => ‖H p - v p.2‖) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · exact Filter.Eventually.of_forall (fun p => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin (a := ((0, y) : Point n)) (s := cylinder n R)] with p hp
      exact hH p hp
  have hdiff : Tendsto (fun p => H p - v p.2) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  change Tendsto H F (𝓝 (v y))
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add (hv.tendsto.comp hsnd)

private theorem positive_indicial_gap (k : ℕ) {α : ℝ≥0} {γ gap : ℝ}
    (hαγ : (α : ℝ) < γ) (hgap : gap = γ * (γ + k)) : 0 < gap := by
  rw [hgap]
  exact mul_pos (α.coe_nonneg.trans_lt hαγ)
    (add_pos_of_pos_of_nonneg (α.coe_nonneg.trans_lt hαγ) (Nat.cast_nonneg k))

set_option maxHeartbeats 900000 in
/-- The weighted estimate with nonzero forcing trace in spectral coordinates.
The value and angular image have the indicated nonzero traces, while the
weighted first and second derivatives vanish to order α. -/
theorem exists_superlinear_weighted_spectral_estimate (k n : ℕ) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {γ gap : ℝ} (hαγ : (α : ℝ) < γ)
    (hgap : gap = γ * (γ + k)) :
    let hgap₀ := positive_indicial_gap k hαγ hgap
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
      {q Aq f : Point n → CountableAngularModes} {Manchor Mbound : ℝ≥0},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∀ p ∈ cylinder n 1, ‖q p‖ ≤ (Mbound : ℝ)) →
      (∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ (Manchor : ℝ)) →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, ∀ i, Aq p i = (eigen i : ℂ) * q p i) →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p = f p + Aq p) →
      let M := (cylHolder α 1 f).toNNReal + Manchor
      ∃ G : Vec n → CountableAngularModes,
        (∀ y ∈ ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
        HolderWith (cylHolder α 1 f).toNNReal α G ∧
        ∀ j : SuperlinearSpineComponent n, ∃ H : Point n → CountableAngularModes,
          (∀ p ∈ cylinder n (1 / 2), ∀ i, H p i = superlinearPointSpectralTerm j.term eigen q p i) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ∀ q ∈ cylinder n (1 / 2),
            ‖H p - H q‖ ≤ (↑(C * M) : ℝ) * jointDist p q ^ (α : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p -
            superlinearSpectralSpineValue hgap₀ eigen heigen G j p.2‖ ≤
              (↑(C * M) : ℝ) * p.1 ^ (α : ℝ)) ∧
          (∀ y ∈ ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) H y
            (superlinearSpectralSpineValue hgap₀ eigen heigen G j y)) := by
  intro hgap₀
  obtain ⟨C₀, hC₀⟩ := exists_superlinear_zero_trace_point_estimate k n hα₀ hα₁ hαγ hgap
    (SuperlinearSpineComponent.term (n := n))
  obtain ⟨D, hD, hDlift⟩ := exists_superlinearSpectralLiftValue_bounds n hgap₀
  let D₀ : ℝ≥0 := ⟨D, hD⟩
  obtain ⟨B, hB, hLift⟩ := exists_superlinear_spectral_trace_lift k n hgap₀
  let K : ℝ≥0 := ⟨1 + 2 * gap⁻¹ + B, by positivity⟩
  refine ⟨C₀ * K + D₀, ?_⟩
  intro eigen heigen q Aq f Ma Mb hq hqnorm hqa hf hAq heq M
  let F := (cylHolder α 1 f).toNNReal
  let Ainv := superlinearAngularInverse hgap₀ eigen heigen
  obtain ⟨G, hGtrace, hGhold, hSsize, hShold, hSapprox, hqLift, hLgraph, hLiftEq,
    hqLnorm, _, hf₀size, hf₀hold⟩ := hLift eigen heigen hα₀ hα₁ hf
  let S := traceMollify (standardTraceBump n) G
  let qLift := fun p => -Ainv (S p)
  let q₀ := q - qLift
  let A₀ := fun p => Aq p + S p
  let f₀ := fun p => f p - S p + Ainv (normalizedSuperlinearBase k S p)
  have hU : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hq₀ : ContDiffOn ℝ 2 q₀ (cylinder n 1) := hq.sub hqLift
  have hF : (F : ℝ) = (cylHolder α 1 f).toReal := ENNReal.coe_toNNReal_eq_toReal _
  have hA₀ (p : Point n) (hp : p ∈ cylinder n 1) (i : ℕ) :
      A₀ p i = (eigen i : ℂ) * q₀ p i := by
    have hi : (eigen i : ℂ) * qLift p i = -(S p) i := hLgraph p i
    change (Aq p + S p) i = (eigen i : ℂ) * (q p - qLift p) i
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, mul_sub, hAq p hp,
      hi, sub_neg_eq_add]
  have heq₀ (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k q₀ p = f₀ p + A₀ p := by
    change normalizedSuperlinearBase k (q - qLift) p = f₀ p + A₀ p
    rw [normalizedSuperlinearBase_sub k (hq.contDiffAt (hU.mem_nhds hp))
      (hqLift.contDiffAt (hU.mem_nhds hp)), heq p hp]
    have h := hLiftEq p hp
    change normalizedSuperlinearBase k qLift p + S p = f p - f₀ p at h
    rw [eq_sub_of_add_eq h]
    change f p + Aq p - (f p - f₀ p - S p) = f₀ p + (Aq p + S p)
    abel
  have hM₁ : F ≤ M := le_add_of_nonneg_right zero_le
  have hI : 2 * gap⁻¹ ≤ (K : ℝ) := by
    change _ ≤ 1 + 2 * gap⁻¹ + B
    linarith only [hB]
  have hK₁ : (1 : ℝ) ≤ K := by
    change _ ≤ 1 + 2 * gap⁻¹ + B
    linarith only [hB, inv_nonneg.mpr hgap₀.le]
  have hK₂ : B ≤ (K : ℝ) := by
    change _ ≤ 1 + 2 * gap⁻¹ + B
    linarith only [inv_nonneg.mpr hgap₀.le]
  let I : ℝ≥0 := ⟨2 * gap⁻¹, by positivity⟩
  have hLnorm (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖qLift p‖ ≤ (2 * gap⁻¹) * F := by rw [hF]; exact hqLnorm p hp
  have hMb₀ (p : Point n) (hp : p ∈ cylinder n 1) : ‖q₀ p‖ ≤ (↑(Mb + I * F) : ℝ) :=
    (norm_sub_le (q p) (qLift p)).trans (add_le_add (hqnorm p hp) (hLnorm p hp))
  have hMa₀ (p : Point n) (hp : p ∈ cylinder n 1) : p.1 * ‖q₀ p‖ ≤ (↑(K * M) : ℝ) := by
    calc
      _ ≤ p.1 * (‖q p‖ + ‖qLift p‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.1.1.le
      _ ≤ (Ma : ℝ) + (2 * gap⁻¹) * F := by
        rw [mul_add]
        exact add_le_add (hqa p hp) ((mul_le_of_le_one_left (norm_nonneg _) hp.1.2.le).trans (hLnorm p hp))
      _ ≤ (K : ℝ) * Ma + (K : ℝ) * F := add_le_add (le_mul_of_one_le_left Ma.coe_nonneg hK₁)
        (mul_le_mul_of_nonneg_right hI F.coe_nonneg)
      _ = _ := by change _ = (K : ℝ) * (F + Ma); ring
  have hFbound : B * (F : ℝ) ≤ (↑(K * M) : ℝ) :=
    mul_le_mul hK₂ (by exact_mod_cast hM₁) F.coe_nonneg K.coe_nonneg
  have hfSize (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f₀ p‖ ≤ (↑(K * M) : ℝ) * p.1 ^ (α : ℝ) := by
    refine (hf₀size p hp).trans ?_
    rw [← hF]
    exact mul_le_mul_of_nonneg_right hFbound (Real.rpow_nonneg hp.1.1.le _)
  have hfHold (p : Point n) (hp : p ∈ cylinder n 1) (w : Point n) (hw : w ∈ cylinder n 1) :
      ‖f₀ p - f₀ w‖ ≤ (↑(K * M) : ℝ) * jointDist p w ^ (α : ℝ) := by
    refine (hf₀hold p hp w hw).trans ?_
    rw [← hF]
    exact mul_le_mul_of_nonneg_right hFbound (Real.rpow_nonneg (by unfold jointDist; positivity) _)
  refine ⟨G, hGtrace, hGhold, ?_⟩
  intro j
  obtain ⟨H₀, hH₀, hHsize, hHhold⟩ :=
    hC₀ eigen heigen hq₀ hMb₀ hMa₀ hfSize hfHold hA₀ heq₀ j
  let HLift := superlinearSpectralLiftValue hgap₀ eigen heigen G j
  obtain ⟨hLsup, hLrate, hLinc⟩ := hDlift eigen heigen hα₀ hGhold
    (by intro p hp; rw [hF]; exact hSsize p hp)
    (by intro p hp; rw [hF]; exact hSapprox p hp)
    (by intro p w; rw [hF]; exact hShold p w) j
  have hsub : cylinder n (1 / 2) ⊆ cylinder n 1 := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, ball_subset_ball (by norm_num) hp.2⟩
  have hDF : D * (F : ℝ) ≤ D * M := mul_le_mul_of_nonneg_left (by exact_mod_cast hM₁) hD
  have hconst : (↑(C₀ * (K * M)) : ℝ) + D * M = (↑((C₀ * K + D₀) * M) : ℝ) := by
    change (C₀ : ℝ) * ((K : ℝ) * M) + D * M = ((C₀ : ℝ) * K + D) * M
    ring
  have hRate (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖H₀ p + HLift p - superlinearSpectralSpineValue hgap₀ eigen heigen G j p.2‖ ≤
        (↑((C₀ * K + D₀) * M) : ℝ) * p.1 ^ (α : ℝ) := by
    rw [add_sub_assoc]
    calc
      _ ≤ ‖H₀ p‖ + ‖HLift p - superlinearSpectralSpineValue hgap₀ eigen heigen G j p.2‖ := norm_add_le _ _
      _ ≤ (↑(C₀ * (K * M)) : ℝ) * p.1 ^ (α : ℝ) + (D * M) * p.1 ^ (α : ℝ) :=
        add_le_add (hHsize p hp) ((hLrate p (hsub hp)).trans
          (mul_le_mul_of_nonneg_right hDF (Real.rpow_nonneg hp.1.1.le _)))
      _ = _ := by rw [← add_mul, hconst]
  refine ⟨fun p => H₀ p + HLift p, ?_, ?_, ?_, hRate, ?_⟩
  · intro p hp i
    change (H₀ p + HLift p) i = _
    simp only [lp.coeFn_add, Pi.add_apply, hH₀ p hp i]
    change superlinearPointSpectralTerm j.term eigen (q - qLift) p i +
      superlinearSpectralLiftValue hgap₀ eigen heigen G j p i = _
    rw [superlinearSpectralLiftValue_coeff hgap₀ eigen heigen hα₀ hGhold j (hsub hp) i,
      superlinearPointSpectralTerm_sub j.term eigen (hq.contDiffAt (hU.mem_nhds (hsub hp)))
        (hqLift.contDiffAt (hU.mem_nhds (hsub hp)))]
    simp only [sub_add_cancel]
  · intro p hp
    have hr : p.1 ^ (α : ℝ) ≤ 1 :=
      Real.rpow_le_one hp.1.1.le (hp.1.2.trans (by norm_num)).le α.coe_nonneg
    calc
      _ ≤ ‖H₀ p‖ + ‖HLift p‖ := norm_add_le _ _
      _ ≤ (↑(C₀ * (K * M)) : ℝ) + D * M :=
        add_le_add ((hHsize p hp).trans
          (mul_le_of_le_one_right (by positivity) hr)) ((hLsup p (hsub hp)).trans hDF)
      _ = _ := hconst
  · intro p hp w hw
    have hd : 0 ≤ jointDist p w ^ (α : ℝ) := Real.rpow_nonneg (by unfold jointDist; positivity) _
    rw [add_sub_add_comm]
    calc
      _ ≤ ‖H₀ p - H₀ w‖ + ‖HLift p - HLift w‖ := norm_add_le _ _
      _ ≤ (↑(C₀ * (K * M)) : ℝ) * jointDist p w ^ (α : ℝ) +
          (D * M) * jointDist p w ^ (α : ℝ) :=
        add_le_add (hHhold p hp w hw)
          ((hLinc p (hsub hp) w (hsub hw)).trans (mul_le_mul_of_nonneg_right hDF hd))
      _ = _ := by rw [← add_mul, hconst]
  · intro y _
    exact has_spine_value_of_radial_error (show (0 : ℝ) < α by exact_mod_cast hα₀)
      (continuous_superlinearSpectralSpineValue hgap₀ eigen heigen (hGhold.continuous hα₀) j).continuousAt hRate

end

end Schauder
