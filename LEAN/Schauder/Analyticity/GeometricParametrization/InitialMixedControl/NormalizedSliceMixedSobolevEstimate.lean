import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceMixedChartComparison
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularDirectionalJets
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularSobolevRealization
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularPhysicalSobolevJets

/-! # From joint chart estimates to the three physical angular Sobolev norms -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

set_option cleanup.letToHave false in
set_option maxHeartbeats 1500000 in
/-- Uniform mixed chart bounds and the frozen tangent identity supply all three
physical Sobolev operator-norm estimates for the very same solved normal fields. -/
theorem AnnularChartCover.exists_physicalAngularSobolevBound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℕ → ℝ) (hK : ∀ m, 0 ≤ K m) :
    ∃ Cs : ℕ → ℝ, (∀ s, 0 ≤ Cs s) ∧
    ∀ (v₀ v₁ : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d)) {a : ℝ}, 0 ≤ a →
      UnitSliceMixedChartJetComparison C v₀ v₁ K a →
      (∀ e ∈ unitAnnulusNormalizedBase n, v₀ e = e.1 • χ) →
      ContDiffOn ℝ ∞ v₁ (unitAnnulusNormalizedBase n) →
      (∀ e ∈ unitAnnulusNormalizedBase n, ∀ θ, v₁ e θ ∈ sphericalNormalFiber Γ θ) →
      (∀ θ, χ θ ∈ sphericalNormalFiber Γ θ) →
      ∀ (y : Vec n) {ρ : ℝ}, 0 < ρ → ∀ s,
        PhysicalAnnularAngularSobolevBound A hsphere s (annularPhysicalHeightQuotient y ρ v₁)
          χ y ρ (Cs s * a) := by
  obtain ⟨D,hD,hdiv⟩ := exists_unitSliceMixedChartJetComparison_divRadius (n := n) C K hK
  obtain ⟨J,hJ,hdir⟩ := exists_weighted_mixedAngularJet_bounds (X := Vec l) (Y := Vec d) n D hD
  choose M hM hSob using fun s => C.exists_weighted_directional_sobolev_bounds (n := n) hsphere J hJ s
  let c (s j : ℕ) := 2 * (1 + ((n+1 : ℕ) : ℝ)^j) * M s j
  have hc (s j : ℕ) : 0 ≤ c s j := mul_nonneg (by positivity) (hM s j)
  let Cs (s : ℕ) := ∑ j ∈ Finset.range 3, c s j
  have hCs (s : ℕ) : 0 ≤ Cs s := Finset.sum_nonneg (fun j _ => hc s j)
  refine ⟨Cs,hCs,?_⟩
  intro v₀ v₁ χ a ha hm hfrozen hv hn hχ y ρ hρ s
  let S := unitAnnulusNormalizedBase n
  let B := ball ((1,0) : Point n) (1/8)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hB : B ⊆ S := ball_subset_closedBall.trans (closedBall_subset_unitAnnulusNormalizedBase n)
  let q := fun e : Point n => e.1⁻¹ • v₁ e
  let V := weightedAngularHeightJet q χ
  let F (b : Fin C.count) (z : Point n × Vec l) :=
    q z.1 (A.param (C.index b) z.2) - χ (A.param (C.index b) z.2)
  have hF (e : Point n) (he : e ∈ S) (b : Fin C.count) (p : Vec l)
      (hp : p ∈ closedBall (C.center b) (C.radius b)) :
      ContDiffAt ℝ ∞ (F b) (e,p) ∧ ∀ m, ‖iteratedFDeriv ℝ m (F b) (e,p)‖ ≤ D m*a := by
    let f (z : Point n × Vec l) := z.1.1⁻¹ •
      (v₁ z.1 (A.param (C.index b) z.2) - v₀ z.1 (A.param (C.index b) z.2))
    have h := hdiv ha hm e he b p hp
    have hEq : F b =ᶠ[𝓝 (e,p)] f := by
      have hpre : ∀ᶠ z : Point n × Vec l in 𝓝 (e,p), z.1 ∈ S := (hS.preimage continuous_fst).mem_nhds he
      filter_upwards [hpre] with z hz
      have hr : z.1.1 ≠ 0 := (lt_trans (by norm_num) hz.1.1).ne'
      change z.1.1⁻¹ • v₁ z.1 _ - χ _ = z.1.1⁻¹ • (v₁ z.1 _ - v₀ z.1 _)
      rw [hfrozen z.1 hz,ContinuousMap.smul_apply,smul_sub,smul_smul,inv_mul_cancel₀ hr,one_smul]
    refine ⟨h.1.congr_of_eventuallyEq hEq,?_⟩
    intro m
    rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
    exact h.2 m
  have hqs (e : Point n) (he : e ∈ S) (θ : Γ) : ContDiffAt ℝ ∞ (fun b => q b θ - χ θ) e := by
    let ev : C(Γ,Vec d) →L[ℝ] Vec d := ContinuousMap.evalCLM ℝ θ
    have hev : ContDiffAt ℝ ∞ (ev ∘ v₁) e :=
      ev.contDiff.contDiffAt.comp e (hv.contDiffAt (hS.mem_nhds he))
    change ContDiffAt ℝ ∞ (fun b : Point n => b.1⁻¹ • (ev ∘ v₁) b - χ θ) e
    exact (((contDiffAt_fst.inv (lt_trans (by norm_num) he.1.1).ne').smul hev).sub contDiffAt_const)
  have hsmooth (j : ℕ) (e : Point n) (he : e ∈ B) (w : Fin j → Point n)
      (b : Fin C.count) (p : Vec l) (hp : p ∈ closedBall (C.center b) (C.radius b)) :
      ContDiffAt ℝ ∞ (fun z => V j e (A.param (C.index b) z) w) p :=
    (mixedAngularJet_smooth w (hF e (hB he) b p hp).1).const_smul (e.1 ^ j)
  have hW (b : Fin C.count) (p : Vec l) (hp : p ∈ closedBall (C.center b) (C.radius b))
      (j : ℕ) (w : Fin j → Point n) (hw : ∀ i, ‖w i‖ ≤ 1) (m : ℕ) :=
    hdir (F := F b) (p := p) ha (fun e he => (hF e he b p hp).1)
      (fun e he => (hF e he b p hp).2) j w hw m
  obtain ⟨u,hu,hbu⟩ := hSob s (fun j e w θ => V j e θ w) ha
    (fun j _ e he w θ => weightedAngularHeightJet_mem q χ j e θ w (hqs e (hB he) θ)
      (by
        filter_upwards [hS.mem_nhds (hB he)] with z hz
        exact (sphericalNormalFiber Γ θ).sub_mem ((sphericalNormalFiber Γ θ).smul_mem _ (hn z hz θ)) (hχ θ)))
    (fun j _ => hsmooth j)
    (fun j _ e he w hw b p hp m => (hW b p hp j w hw m).1 e he)
    (fun j _ e he e' he' w hw b p hp m => by
      rw [fun_iteratedFDeriv_sub_apply ((hsmooth j e he w b p hp).of_le (by simp))
        ((hsmooth j e' he' w b p hp).of_le (by simp))]
      exact (hW b p hp j w hw m).2 e he e' he')
  obtain ⟨T,hT,hbound⟩ := exists_weighted_sobolev_multilinear_realization hsphere s (V := V) u
    (fun j => M s j * a) (fun j => mul_nonneg (hM s j) ha) hu hbu
  apply physicalAnnularAngularSobolevBound_of_rescaled A hsphere s v₁ χ y hρ _ T u
    (fun e he θ => hqs e (hB he) θ) hu hT hbound
  intro j hj
  have hjCs : c s j ≤ Cs s := Finset.single_le_sum (fun i _ => hc s i) (Finset.mem_range.mpr (by omega))
  have hd : 0 ≤ ((n+1 : ℕ) : ℝ)^j := by positivity
  have hmajor {b : ℝ} (hb : b ≤ 2 * (1 + ((n+1 : ℕ) : ℝ)^j)) :
      b * (M s j * a) ≤ Cs s * a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hb (hM s j)).trans hjCs) ha
  exact ⟨hmajor (by linarith only [hd]),hmajor (by linarith only [hd])⟩

end Schauder.Analyticity
