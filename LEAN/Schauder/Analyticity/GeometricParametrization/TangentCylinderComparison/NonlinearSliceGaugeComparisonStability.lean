import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonPath
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionShortPath

/-! # Higher Hölder comparison of the two normalized gauge zeros -/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem HorizontalHolderBound.congr_of_isOpen {S : Set E} (hS : IsOpen S) {f g : E → Y}
    {N : ℕ} {γ B : ℝ} (h : HorizontalHolderBound S f N γ B) (heq : EqOn f g S) :
    HorizontalHolderBound S g N γ B := by
  have hJ (m : ℕ) (p : E) (hp : p ∈ S) : iteratedFDeriv ℝ m f p = iteratedFDeriv ℝ m g p := by
    have hnear : f =ᶠ[𝓝 p] g := by
      filter_upwards [hS.mem_nhds hp] with x hx
      exact heq hx
    exact (hnear.iteratedFDeriv ℝ m).eq_of_nhds
  exact ⟨fun j hj p hp => hJ j p hp ▸ h.1 j hj p hp,fun p hp q hq => by
    rw [← hJ N p hp,← hJ N q hq]
    exact h.2 p hp q hq⟩

private theorem affine_gaugeResidual_eq (M₀ M₁ : E × X → Y) (a t : ℝ) (e : E) (z : X) :
    affineIntersectionResidual M₀ (ContinuousLinearMap.id ℝ (E × X)) (0 : E × X → Y)
      (a⁻¹ • (M₁-M₀)) ((t,e),z) = gaugeResidualMix M₀ M₁ (t/a) (e,z) := by
  simp only [affineIntersectionResidual,gaugeResidualMix,Pi.zero_apply,add_zero,
    id_apply,Pi.smul_apply,Pi.sub_apply]
  rw [smul_smul,← div_eq_mul_inv,smul_sub,sub_smul,one_smul]
  abel

/-- Two roots satisfying the physical moment equations are close in all base jets
through order `N` and in the order-`N` Hölder seminorm. The uniform constant is
chosen before either residual or either zero. The small factor is required only
for the difference of the moments at identical trial parameters. The inverse
model may depend on the base radius. -/
theorem exists_gaugeZeroPair_holderBound [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (N : ℕ) (H K : ℝ)
    (hH : 0 ≤ H) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M₀ M₁ : E × X → Y) (g₀ g₁ : E → X) (L : E → X ≃L[ℝ] Y)
      {S : Set E} {R a γ : ℝ}, IsOpen S → Convex ℝ S → 0 < R → 0 ≤ a → a ≤ 1 →
      0 ≤ γ → γ ≤ 1 →
      (∀ e ∈ S, ‖(L e).symm.toContinuousLinearMap‖ ≤ K) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R, ContDiffAt ℝ ∞ M₀ (e,z) ∧ ContDiffAt ℝ ∞ M₁ (e,z)) →
      (∀ e ∈ S, ‖(L e).symm (M₀ (e,0))‖ ≤ R/16 ∧ ‖(L e).symm (M₁ (e,0))‖ ≤ R/16) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        let err (M : E × X → Y) := (L e).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => M (e,x)) z)
          - ContinuousLinearMap.id ℝ X
        ‖err M₀‖ ≤ 1/16 ∧ ‖err M₁‖ ≤ 1/16) →
      (∀ e ∈ S, ∀ z ∈ ball (0:X) R, ∀ j ≤ N+2,
        ‖iteratedFDeriv ℝ j M₀ (e,z)‖ ≤ H ∧ ‖iteratedFDeriv ℝ j (M₁-M₀) (e,z)‖ ≤ H*a) →
      (∀ e ∈ S, g₀ e ∈ closedBall (0:X) R ∧ M₀ (e,g₀ e)=0 ∧
        g₁ e ∈ closedBall (0:X) R ∧ M₁ (e,g₁ e)=0) →
      HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (C*a) := by
  let I := ContinuousLinearMap.id ℝ (E × X)
  obtain ⟨C,hC,hest⟩ := exists_shortIntersectionPath_holderBound (Y := Y) I N H H (2*K)
    hH hH (by positivity)
  refine ⟨C,hC,?_⟩
  intro M₀ M₁ g₀ g₁ L S R a γ hS hconv hR ha ha₁ hγ hγ₁ hL hsm hcent hJac hJ hroots
  obtain ⟨P,hP,hpath⟩ := exists_gaugeZeroComparisonPath M₀ M₁ hS hR L hL hsm hcent hJac
  let v := a⁻¹ • (M₁-M₀)
  let g (p : ℝ × E) := P (p.1/a,p.2)
  let D := affineIntersectionResidual M₀ I (0 : E × X → Y) v
  have hres (t : ℝ) (e : E) (z : X) : D ((t,e),z) = gaugeResidualMix M₀ M₁ (t/a) (e,z) :=
    affine_gaugeResidual_eq M₀ M₁ a t e z
  have htime (t : ℝ) (ht : t ∈ Icc 0 a) : t/a ∈ Ioo (-1:ℝ) 2 := by
    rcases ha.eq_or_lt with rfl | hpos
    · norm_num
    · have h₀ := div_nonneg ht.1 hpos.le
      have h₁ := (div_le_one hpos).mpr ht.2
      exact ⟨by linarith,by linarith⟩
  have hfinal := hest M₀ 0 v g (S := S) (a := a) (γ := γ) hconv ha ha₁ hγ hγ₁
    (fun t ht e he => by
      let z := g (t,e)
      have htI := htime t ht
      have hz : z ∈ ball 0 R := (hpath _ htI e he).1
      have hs := hsm e he z (ball_subset_closedBall hz)
      have hd : ContDiffAt ℝ ∞ (M₁-M₀) (e,z) := hs.2.sub hs.1
      have hP' := hP.contDiffAt ((isOpen_Ioo.prod hS).mem_nhds (show (t/a,e) ∈ Ioo (-1:ℝ) 2 ×ˢ S from ⟨htI,he⟩))
      have hlin : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1/a,q.2)) :=
        (contDiff_fst.div_const _).prodMk contDiff_snd
      have hgAt : ContDiffAt ℝ ∞ g (t,e) := hP'.comp (t,e) hlin.contDiffAt
      have hvAt : ContDiffAt ℝ ∞ v (e,z) := hd.const_smul a⁻¹
      refine ⟨hgAt,hs.1,contDiffAt_const,hvAt,?_,?_,fun j hj => (hJ e he z hz j hj).1,?_,?_⟩
      · have hnear := (hlin.continuous.continuousAt (x := (t,e))).preimage_mem_nhds
          ((isOpen_Ioo.prod hS).mem_nhds (show (t/a,e) ∈ Ioo (-1:ℝ) 2 ×ˢ S from ⟨htI,he⟩))
        filter_upwards [hnear] with p hp
        exact (hres p.1 p.2 _).trans (hpath _ hp.1 _ hp.2).2.1
      · have hEq : (fun x => D ((t,e),x)) = fun x => gaugeResidualMix M₀ M₁ (t/a) (e,x) :=
          funext (hres t e)
        change ∀ w, ‖w‖ ≤ 2*K*‖fderiv ℝ (fun x => D ((t,e),x)) z w‖
        rw [hEq]
        exact (hpath _ htI e he).2.2.2
      · intro j hj
        cases j with
        | zero => simpa only [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using hH
        | succ j =>
          change ‖iteratedFDeriv ℝ (j+1) (fun _ : E × X => (0:Y)) (e,z)‖ ≤ H
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,norm_zero]
          exact hH
      · intro j hj
        change ‖iteratedFDeriv ℝ j (a⁻¹ • (M₁-M₀)) (e,z)‖ ≤ H
        rw [iteratedFDeriv_const_smul_apply (a := a⁻¹) (hd.of_le (by simp)),norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ha)]
        apply (mul_le_mul_of_nonneg_left (hJ e he z hz j hj).2 (inv_nonneg.mpr ha)).trans
        rcases ha.eq_or_lt with rfl | hpos
        · simpa using hH
        · exact le_of_eq (by field_simp))
  apply hfinal.congr_of_isOpen hS
  intro e he
  have h₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  have h₁ : (1:ℝ) ∈ Ioo (-1:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨hz₀,hr₀,hz₁,hr₁⟩ := hroots e he
  have hbase : P (0,e) = g₀ e :=
    ((hpath 0 h₀ e he).2.2.1 _ hz₀ (by simpa [gaugeResidualMix] using hr₀)).symm
  have hend : P (a/a,e) = g₁ e := by
    by_cases ha0 : a=0
    · subst a
      rw [zero_div]
      let z := P (0,e)
      have hdiff := (hJ e he z (hpath _ h₀ e he).1 0 (by omega)).2
      rw [norm_iteratedFDeriv_zero,mul_zero,norm_le_zero_iff,Pi.sub_apply,sub_eq_zero] at hdiff
      have hzero : M₀ (e,z) = 0 := by simpa [gaugeResidualMix,z] using (hpath _ h₀ e he).2.1
      have hq := (hpath _ h₁ e he).2.2.1 z (ball_subset_closedBall (hpath _ h₀ e he).1)
        (by simpa [gaugeResidualMix,hdiff] using (hdiff.trans hzero : M₁ (e,z)=0))
      have hq' := (hpath _ h₁ e he).2.2.1 _ hz₁ (by simpa [gaugeResidualMix] using hr₁)
      exact hq.trans hq'.symm
    · rw [div_self ha0]
      exact ((hpath _ h₁ e he).2.2.1 _ hz₁ (by simpa [gaugeResidualMix] using hr₁)).symm
  simp only [g,zero_div,hbase,hend]

end

end Schauder.Analyticity
