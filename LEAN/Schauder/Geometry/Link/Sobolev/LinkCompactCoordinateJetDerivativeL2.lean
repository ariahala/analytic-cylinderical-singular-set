import Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal NNReal

private theorem eLpNorm_two_sum_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ a ∈ S, AEStronglyMeasurable (g a) μ) :
    AEStronglyMeasurable (fun p => ∑ a ∈ S, g a p) μ ∧
      eLpNorm (fun p => ∑ a ∈ S, g a p) 2 μ ≤ ∑ a ∈ S, eLpNorm (g a) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · exact measurable_const.aestronglyMeasurable
    · change eLpNorm (0 : α → ℝ) 2 μ ≤ 0
      simp
  | insert a S ha ih =>
    have hga := hg a (Finset.mem_insert_self a S)
    obtain ⟨hS, hle⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hadd :
        eLpNorm (g a + (fun p => ∑ b ∈ S, g b p)) 2 μ ≤
          eLpNorm (g a) 2 μ + eLpNorm (fun p => ∑ b ∈ S, g b p) 2 μ := by
      apply eLpNorm_add_le <;> first | exact hga | exact hS | norm_num
    simp only [Finset.sum_insert ha]
    exact ⟨hga.add hS, hadd.trans (add_le_add le_rfl hle)⟩

private theorem eLpNorm_two_sum_norms_le {α ι E : Type*}
    [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E] {μ : Measure α}
    (q : ι → α → E) (c : ι → ℝ≥0) (V : ℝ≥0∞)
    (hq : ∀ a, AEStronglyMeasurable (q a) μ)
    (hbound : ∀ a, eLpNorm (q a) 2 μ ≤ (c a : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => ∑ a, ‖q a p‖) μ ∧
      eLpNorm (fun p => ∑ a, ‖q a p‖) 2 μ ≤ ((∑ a, c a : ℝ≥0) : ℝ≥0∞) * V := by
  obtain ⟨hm, hsum⟩ :=
    eLpNorm_two_sum_le (μ := μ) Finset.univ (fun a p => ‖q a p‖)
      (fun a _ => (hq a).norm)
  have hcoe (S : Finset ι) :
      ((∑ a ∈ S, c a : ℝ≥0) : ℝ≥0∞) = ∑ a ∈ S, (c a : ℝ≥0∞) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp only [Finset.sum_insert ha, ENNReal.coe_add, ih]
  refine ⟨hm, hsum.trans ?_⟩
  calc
    (∑ a, eLpNorm (fun p => ‖q a p‖) 2 μ) ≤ ∑ a, (c a : ℝ≥0∞) * V := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [eLpNorm_norm] <;> first | exact hbound a | exact hq a
    _ = _ := by rw [← Finset.sum_mul, hcoe Finset.univ]

set_option maxHeartbeats 2000000 in

/-- On a compact chart piece, the ordinary derivative of an order-`j`
coordinate component is controlled by the represented Sobolev jet through
order `j + 1`. -/
theorem LinkAtlas.exists_eLpNorm_fderiv_linkChartJet_le_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hsource : K ⊆ (A.param i).source)
    (j : ℕ) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkSobolev A (j + 1)),
      (∀ t : LinkJetIndex A (j + 1), ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v.val t) p = weightedJetComponent A u t p) →
      ∀ I : Fin j → Fin l,
        eLpNorm (fun p => fderiv ℝ
          (fun x => linkChartJet (A.param i) u.val j x I) p) 2
          ((volume : Measure (Vec l)).restrict K) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  classical
  let μ : Measure (Vec l) := (volume : Measure (Vec l)).restrict K
  obtain ⟨B₀, hB₀, hpoint⟩ :=
    A.exists_norm_fderiv_linkChartJet_le_on_compact hsphere i j hK hsource
  let B : ℝ≥0 := ⟨B₀, hB₀⟩
  choose c₀ hc₀ using fun I : Fin j → Fin l =>
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere (le_refl j) i K hK hsource I
  choose c₁ hc₁ using fun I : Fin (j + 1) → Fin l =>
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere (le_refl (j + 1)) i K hK hsource I
  let C₀ : ℝ≥0 := ∑ I, c₀ I
  let C₁ : ℝ≥0 := ∑ I, c₁ I
  refine ⟨B * (C₀ + C₁), ?_⟩
  intro u v hv I
  let h : j ≤ j + 1 := Nat.le_succ j
  let w : LinkJetL2 A j := restrictLinkJetCLM A h v.val
  have hw : ∀ t : LinkJetIndex A j, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (w t) p = weightedJetComponent A u t p := by
    intro t
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      (restrictLinkJetCLM A h v.val t) p = weightedJetComponent A u t p
    filter_upwards [hv ⟨⟨t.1.val,
      Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩] with p hp
    rw [restrictLinkJetCLM_apply]
    exact hp
  have hwle : ‖w‖ ≤ ‖v‖ := norm_restrictLinkJetCLM_apply_le A h v.val
  let V : ℝ≥0∞ := ENNReal.ofReal ‖v‖
  let x := A.param i
  let Q (k : ℕ) (J : Fin k → Fin l) (p : Vec l) : Vec d :=
    linkChartJet x u.val k p J
  let D (p : Vec l) := fderiv ℝ (Q j I) p
  let G (k : ℕ) (p : Vec l) : ℝ := ∑ J : Fin k → Fin l, ‖Q k J p‖
  let F (p : Vec l) : ℝ := G j p + G (j + 1) p
  have hQm (k : ℕ) (J : Fin k → Fin l) : AEStronglyMeasurable (Q k J) μ := by
    have hQ : ContinuousOn (Q k J) K :=
      (A.contDiffOn_linkChartJet hsphere u i k J 0).continuousOn.mono hsource
    exact hQ.aestronglyMeasurable hK.measurableSet
  have hwV : ENNReal.ofReal ‖w‖ ≤ V := ENNReal.ofReal_le_ofReal hwle
  have h₀ (J : Fin j → Fin l) : eLpNorm (Q j J) 2 μ ≤ (c₀ J : ℝ≥0∞) * V := by
    refine (hc₀ J u w hw).trans ?_
    gcongr <;> exact hwV
  have h₁ (J : Fin (j + 1) → Fin l) :
      eLpNorm (Q (j + 1) J) 2 μ ≤ (c₁ J : ℝ≥0∞) * V :=
    hc₁ J u v.val hv
  obtain ⟨hm₀, hG₀⟩ := eLpNorm_two_sum_norms_le (Q j) c₀ V (hQm j) h₀
  obtain ⟨hm₁, hG₁⟩ := eLpNorm_two_sum_norms_le (Q (j + 1)) c₁ V (hQm (j + 1)) h₁
  have hFm : AEStronglyMeasurable F μ := hm₀.add hm₁
  have hFLp : eLpNorm F 2 μ ≤ ((C₀ : ℝ≥0∞) + (C₁ : ℝ≥0∞)) * V := by
    calc
      eLpNorm F 2 μ ≤ eLpNorm (G j) 2 μ + eLpNorm (G (j + 1)) 2 μ := by
        change eLpNorm (G j + G (j + 1)) 2 μ ≤ _
        apply eLpNorm_add_le <;> first | exact hm₀ | exact hm₁ | norm_num
      _ ≤ (C₀ : ℝ≥0∞) * V + (C₁ : ℝ≥0∞) * V := add_le_add hG₀ hG₁
      _ = _ := (add_mul _ _ _).symm
  have hDm : AEStronglyMeasurable D μ := by
    refine (show ContinuousOn D K from ?_).aestronglyMeasurable hK.measurableSet
    intro p hp
    exact (((A.contDiffOn_linkChartJet hsphere u i j I 1).contDiffAt
      (x.open_source.mem_nhds (hsource hp))).continuousAt_fderiv
        (by norm_num)).continuousWithinAt
  have hBFm : AEStronglyMeasurable (fun p => (B : ℝ) * F p) μ :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Vec l => (B : ℝ)) μ).mul hFm
  have hmono : ∀ᵐ p ∂μ, ‖D p‖ ≤ ‖(B : ℝ) * F p‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l)))
      hK.measurableSet] with p hp
    have hp' : ‖D p‖ ≤ (B : ℝ) * F p := hpoint u p hp I
    rw [Real.norm_eq_abs]
    exact hp'.trans (le_abs_self _)
  have hmonoₑ : ∀ᵐ p ∂μ, ‖D p‖ₑ ≤ ‖(B : ℝ) * F p‖ₑ := by
    filter_upwards [hmono] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  have hscale : eLpNorm (fun p => (B : ℝ) * F p) 2 μ ≤
      (B : ℝ≥0∞) * eLpNorm F 2 μ := by
    have hB : ‖(B : ℝ)‖ₑ = (B : ℝ≥0∞) := by
      rw [← ofReal_norm, Real.norm_of_nonneg B.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [← hB]
    change eLpNorm ((B : ℝ) • F) 2 μ ≤ _
    exact eLpNorm_const_smul_le
  change eLpNorm D 2 μ ≤ ((B * (C₀ + C₁) : ℝ≥0) : ℝ≥0∞) * V
  calc
    eLpNorm D 2 μ ≤ eLpNorm (fun p => (B : ℝ) * F p) 2 μ := by
      apply eLpNorm_mono_ae <;> first | exact hDm | exact hBFm | exact hmono | exact hmonoₑ
    _ ≤ (B : ℝ≥0∞) * eLpNorm F 2 μ := hscale
    _ ≤ (B : ℝ≥0∞) * (((C₀ : ℝ≥0∞) + (C₁ : ℝ≥0∞)) * V) := by
      gcongr <;> exact hFLp
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_add, mul_assoc]

end Schauder
