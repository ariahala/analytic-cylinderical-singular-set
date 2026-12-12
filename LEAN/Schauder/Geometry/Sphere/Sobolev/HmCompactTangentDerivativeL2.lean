import Schauder.Geometry.Sphere.Sobolev.HmCompactTangentJetL2
import Schauder.Geometry.Sphere.Sobolev.HmTangentProjectionCLM
import Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeL2

/-! Ordinary derivatives of tangent coordinate jets are controlled on
compact chart pieces by the next covariant order. -/

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology NNReal

open private hmChartJet_cons hmTangentProjectionLM
  from Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets
open private exists_nested_opNorm_bound_on_compact exists_christoffel_bound_on_compact
  coordinateJet_le_sum coordinateJet_opNorm_le
  from Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery
open private eLpNorm_two_sum_norms_le
  from Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeL2

noncomputable section

set_option maxHeartbeats 8000000 in
theorem LinkAtlas.exists_norm_fderiv_hmChartJet_le_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (j : ℕ) {K : Set (Vec 2)}
    (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : hmSphere → Vec 3), (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
      (∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m (fun p => u ((A.param i) p))
        (A.param i).source) → ∀ (p : Vec 2), p ∈ K →
      ∀ I : Fin j → Fin 2,
        ‖fderiv ℝ (fun q => hmChartJet (A.param i) u j q I) p‖ ≤
          C * ((∑ J : Fin j → Fin 2, ‖hmChartJet (A.param i) u j p J‖) +
            ∑ J : Fin (j + 1) → Fin 2, ‖hmChartJet (A.param i) u (j + 1) p J‖) := by
  classical
  let x := A.param i
  let P (q : Vec 2) := hmTangentProjectionCLM (x q)
  have hPcont (q : Vec 2) (hq : q ∈ x.source) : ContDiffAt ℝ 1 P q :=
    contDiffAt_hmTangentProjectionCLM A hq 1
  have hDP : ContinuousOn (fderiv ℝ P) K := fun q hq =>
    ((hPcont q (hKs hq)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨M, hM, hDPbound⟩ := exists_nested_opNorm_bound_on_compact hK hDP
  obtain ⟨B, hB, hcoeff⟩ := exists_christoffel_bound_on_compact A i hK hKs
  let L : ℝ := (j : ℝ) * (2 : ℝ) * B
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_two) hB
  let F : ℝ := 1 + L + M
  have hF : 0 ≤ F := add_nonneg (add_nonneg zero_le_one hL) hM
  let C : ℝ := (2 : ℝ) * F
  refine ⟨C, mul_nonneg zero_le_two hF, ?_⟩
  intro u htan hsmooth p hp I
  let W (J : Fin j → Fin 2) (q : Vec 2) := hmChartJet x u j q J
  let V (J : Fin (j + 1) → Fin 2) := hmChartJet x u (j + 1) p J
  let D := fderiv ℝ (W I) p
  let S : ℝ := ∑ J : Fin j → Fin 2, ‖W J p‖
  let T : ℝ := ∑ J : Fin (j + 1) → Fin 2, ‖V J‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvalue (J : Fin j → Fin 2) : ‖W J p‖ ≤ S :=
    coordinateJet_le_sum (fun J => ‖W J p‖) (fun _ => norm_nonneg _) J
  have hnext (J : Fin (j + 1) → Fin 2) : ‖V J‖ ≤ T :=
    coordinateJet_le_sum (fun J => ‖V J‖) (fun _ => norm_nonneg _) J
  have hW : DifferentiableAt ℝ (W I) p :=
    ((A.contDiffOn_hmChartJet u hsmooth i j 1 I).contDiffAt
      (x.open_source.mem_nhds (hKs hp))).differentiableAt (by norm_num)
  have hfixed : (fun q => P q (W I q)) =ᶠ[𝓝 p] W I :=
    Filter.Eventually.of_forall fun q => hmTangentProjectionCLM_hmChartJet x u htan j q I
  have hDp : ‖fderiv ℝ P p‖ ≤ M := hDPbound p hp

  -- Recover the projected derivative from the leading slot of the successor jet.
  let R (a : Fin 2) : Vec 3 :=
    ∑ b : Fin j, ∑ c : Fin 2,
      linkChristoffel x p a (I b) c • W (Function.update I b c) p
  have hcorr (a : Fin 2) : ‖R a‖ ≤ L * S := by
    calc
      ‖R a‖ ≤ ∑ b : Fin j, ‖∑ c : Fin 2,
          linkChristoffel x p a (I b) c • W (Function.update I b c) p‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _b : Fin j, ∑ _c : Fin 2, B * S := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (hcoeff a (I b) c p hp)
          (hvalue (Function.update I b c)) (norm_nonneg _) hB
      _ = L * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, L, mul_assoc]
  have hcoord (a : Fin 2) : ‖D (EuclideanSpace.single a 1)‖ ≤ F * (S + T) := by
    let v : Vec 2 := EuclideanSpace.single a 1
    let J : Fin (j + 1) → Fin 2 := Fin.cons a I
    have hv : ‖v‖ = 1 := by
      simpa only [v, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one a
    have hrec : V J = P p (D v) - R a :=
      calc
        V J = hmTangentProjectionLM (x p) (chartPartial a (W I) p) - R a :=
          hmChartJet_cons x u p j a I
        _ = _ := by
          change hmTangentProjection (x p) (D v) - R a = hmTangentProjectionCLM (x p) (D v) - R a
          rw [hmTangentProjectionCLM_apply]
    have hsolve : P p (D v) = V J + R a :=
      (congrArg (fun z : Vec 3 => z + R a) hrec).trans (sub_add_cancel _ _) |>.symm
    have hproj : ‖P p (D v)‖ ≤ T + L * S := by
      rw [hsolve]
      exact (norm_add_le _ _).trans (add_le_add (hnext J) (hcorr a))
    change ‖D v‖ ≤ F * (S + T)
    calc
      ‖D v‖ ≤ ‖P p (D v)‖ + ‖fderiv ℝ P p‖ * ‖W I p‖ * ‖v‖ :=
        norm_fderiv_le_projected_add_of_eventually_fixed
          ((hPcont p (hKs hp)).differentiableAt (by norm_num)) hW hfixed v
      _ ≤ T + L * S + M * S := by
        rw [hv, mul_one]
        exact add_le_add hproj (mul_le_mul hDp (hvalue I) (norm_nonneg _) hM)
      _ ≤ 1 * (S + T) + L * (S + T) + M * (S + T) := by
        have hTS : T ≤ S + T := le_add_of_nonneg_left hS
        have hST : S ≤ S + T := le_add_of_nonneg_right hT
        rw [one_mul]
        exact add_le_add (add_le_add hTS (mul_le_mul_of_nonneg_left hST hL))
          (mul_le_mul_of_nonneg_left hST hM)
      _ = F * (S + T) := by simp only [F, add_mul]
  change ‖D‖ ≤ C * (S + T)
  calc
    ‖D‖ ≤ (2 : ℝ) * (F * (S + T)) :=
      coordinateJet_opNorm_le D (mul_nonneg hF (add_nonneg hS hT)) hcoord
    _ = C * (S + T) := (mul_assoc _ _ _).symm


set_option maxHeartbeats 2000000 in

/-- On a compact chart piece, the ordinary derivative of an order-`j`
coordinate component is controlled by the represented Sobolev jet through
order `j + 1`. -/
theorem LinkAtlas.exists_eLpNorm_fderiv_hmChartJet_le_on_compact
    (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (K : Set (Vec 2)) (hK : IsCompact K) (hsource : K ⊆ (A.param i).source)
    (j : ℕ) :
    ∃ C : ℝ≥0, ∀ (u : hmSphere → Vec 3), (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
      (∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m (fun p => u ((A.param i) p))
        (A.param i).source) → ∀ (v : LinkJetL2 A (j + 1)),
      (∀ t : LinkJetIndex A (j + 1), ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u t p) →
      ∀ I : Fin j → Fin 2,
        eLpNorm (fun p => fderiv ℝ
          (fun x => hmChartJet (A.param i) u j x I) p) 2
          ((volume : Measure (Vec 2)).restrict K) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  classical
  let μ : Measure (Vec 2) := (volume : Measure (Vec 2)).restrict K
  obtain ⟨B₀, hB₀, hpoint⟩ :=
    A.exists_norm_fderiv_hmChartJet_le_on_compact i j hK hsource
  let B : ℝ≥0 := ⟨B₀, hB₀⟩
  choose c₀ hc₀ using fun I : Fin j → Fin 2 =>
    A.exists_eLpNorm_hmChartJet_le_on_compact (le_refl j) i K hK hsource I
  choose c₁ hc₁ using fun I : Fin (j + 1) → Fin 2 =>
    A.exists_eLpNorm_hmChartJet_le_on_compact (le_refl (j + 1)) i K hK hsource I
  let C₀ : ℝ≥0 := ∑ I, c₀ I
  let C₁ : ℝ≥0 := ∑ I, c₁ I
  refine ⟨B * (C₀ + C₁), ?_⟩
  intro u htan hsmooth v hv I
  let h : j ≤ j + 1 := Nat.le_succ j
  let w : LinkJetL2 A j := restrictLinkJetCLM A h v
  have hw : ∀ t : LinkJetIndex A j, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (w t) p = hmWeightedJet A u t p := by
    intro t
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (restrictLinkJetCLM A h v t) p = hmWeightedJet A u t p
    filter_upwards [hv ⟨⟨t.1.val,
      Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩] with p hp
    rw [restrictLinkJetCLM_apply]
    exact hp
  have hwle : ‖w‖ ≤ ‖v‖ := norm_restrictLinkJetCLM_apply_le A h v
  let V : ℝ≥0∞ := ENNReal.ofReal ‖v‖
  let x := A.param i
  let Q (k : ℕ) (J : Fin k → Fin 2) (p : Vec 2) : Vec 3 :=
    hmChartJet x u k p J
  let D (p : Vec 2) := fderiv ℝ (Q j I) p
  let G (k : ℕ) (p : Vec 2) : ℝ := ∑ J : Fin k → Fin 2, ‖Q k J p‖
  let F (p : Vec 2) : ℝ := G j p + G (j + 1) p
  have hQm (k : ℕ) (J : Fin k → Fin 2) : AEStronglyMeasurable (Q k J) μ := by
    have hQ : ContinuousOn (Q k J) K :=
      (A.contDiffOn_hmChartJet u hsmooth i k 0 J).continuousOn.mono hsource
    exact hQ.aestronglyMeasurable hK.measurableSet
  have hwV : ENNReal.ofReal ‖w‖ ≤ V := ENNReal.ofReal_le_ofReal hwle
  have h₀ (J : Fin j → Fin 2) : eLpNorm (Q j J) 2 μ ≤ (c₀ J : ℝ≥0∞) * V := by
    refine (hc₀ J u htan hsmooth w hw).trans ?_
    gcongr <;> exact hwV
  have h₁ (J : Fin (j + 1) → Fin 2) :
      eLpNorm (Q (j + 1) J) 2 μ ≤ (c₁ J : ℝ≥0∞) * V :=
    hc₁ J u htan hsmooth v hv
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
    exact (((A.contDiffOn_hmChartJet u hsmooth i j 1 I).contDiffAt
      (x.open_source.mem_nhds (hsource hp))).continuousAt_fderiv
        (by norm_num)).continuousWithinAt
  have hBFm : AEStronglyMeasurable (fun p => (B : ℝ) * F p) μ :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Vec 2 => (B : ℝ)) μ).mul hFm
  have hmono : ∀ᵐ p ∂μ, ‖D p‖ ≤ ‖(B : ℝ) * F p‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec 2)))
      hK.measurableSet] with p hp
    have hp' : ‖D p‖ ≤ (B : ℝ) * F p := hpoint u htan hsmooth p hp I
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


end

end Schauder
