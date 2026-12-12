import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionPath
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionShortPath

/-! # Higher Hölder comparison through the moving intersection on a chart -/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem horizontalHolderBound_of_vanishing {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Set E} (hP : IsOpen P) {f : E → Y} (hf : ∀ x ∈ P, f x = 0)
    (m : ℕ) (γ : ℝ) : HorizontalHolderBound P f m γ 0 := by
  have hz (j : ℕ) (p : E) (hp : p ∈ P) : iteratedFDeriv ℝ j f p = 0 := by
    have he : f =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [hP.mem_nhds hp] with x hx
      exact hf x hx
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, norm_zero])
    | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply]
  refine ⟨fun j _ p hp => by rw [hz j p hp, norm_zero], ?_⟩
  intro p hp q hq
  rw [hz m p hp, hz m q hq, sub_self, norm_zero, zero_mul]

private theorem scaledResidual_eq_moving
    (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (u₀ u₁ : ℝ × Vec l × Vec n → Vec d) (a t : ℝ)
    (e : UnitAnnulusSliceParameters B l d n) (z : UnitAnnulusSliceUnknowns A i p₀) :
    affineIntersectionResidual (unitAnnulusIntersectionResidual A i p₀ Θ T 0)
      (unitAnnulusHorizontalArgsL A i p₀) u₀ (a⁻¹ • (u₁-u₀)) ((t,e),z) =
      unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ (t/a) (e,z) := by
  simp only [affineIntersectionResidual, unitAnnulusMovingIntersectionResidual,
    unitAnnulusIntersectionResidual, Pi.zero_apply, add_zero, Pi.smul_apply, Pi.sub_apply]
  change _ + u₀ _ + t • a⁻¹ • (u₁ _ - u₀ _) = _
  rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
  rw [show unitAnnulusHorizontalArgsL (B := B) A i p₀ (e,z) = (z.1,z.2.1,e.2.2.2) from rfl]
  abel

/-- The spatial, angular and trial derivatives of the two roots are compared on their
common open parameter ball. The same bound covers simultaneous changes of radius,
angle, normal displacement and trial parameters. -/
theorem exists_unitAnnulusPathEndpointBound (i : Fin A.count) (p₀ : Vec l) (N : ℕ)
    (M H K : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let Z := ℝ × Vec l × Vec n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : Z → Vec d) (e₀ : E) (z₀ : X) (s R ρ a γ : ℝ) (G : Set Z),
      0 ≤ a → a ≤ 1 → 0 ≤ γ → γ ≤ 1 → IsOpen G →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      (∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R, unitAnnulusHorizontalArgsL A i p₀ (e,z) ∈ G) →
      (let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : Z → Vec d)
       ∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R,
         ContDiffAt ℝ ∞ F (e,z) ∧ ∀ j ≤ N+2, ‖iteratedFDeriv ℝ j F (e,z)‖ ≤ M) →
      ContDiffOn ℝ ∞ u₀ G → ContDiffOn ℝ ∞ u₁ G →
      (∀ j ≤ N+2, ∀ w ∈ G, ‖iteratedFDeriv ℝ j u₀ w‖ ≤ H ∧
        ‖iteratedFDeriv ℝ j (u₁-u₀) w‖ ≤ H*a) →
      HorizontalHolderBound (ball e₀ s) (fun e => P.graph (1,e) - P.graph (0,e)) N γ (C*a) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let Z := ℝ × Vec l × Vec n
  let L : E × X →L[ℝ] Z := unitAnnulusHorizontalArgsL A i p₀
  obtain ⟨C, hC, hcomp⟩ := exists_shortIntersectionPath_holderBound (Y := Vec d) L N M H K hM hH hK
  refine ⟨C, hC, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ a γ G ha ha₁ hγ hγ₁ hG P heBox hzBox hmap hmodel hu₀ hu₁ hJ
  let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : Z → Vec d)
  have hI : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hI' : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  rcases ha.eq_or_lt with heq | ha'
  · subst a
    rw [mul_zero]
    apply horizontalHolderBound_of_vanishing isOpen_ball
    intro e he
    obtain ⟨hz, hzero, _⟩ := P.root 1 hI' e he
    obtain ⟨_, _, huniq⟩ := P.root 0 hI e he
    let z := P.graph (1,e)
    have hdiff := (hJ 0 (by omega) (L (e,z)) (hmap e he z hz)).2
    rw [norm_iteratedFDeriv_zero, mul_zero, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at hdiff
    have hroot : unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ 0 (e,z) = 0 := by
      change unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ 1 (e,z) = 0 at hzero
      change u₁ (z.1,z.2.1,e.2.2.2) = u₀ (z.1,z.2.1,e.2.2.2) at hdiff
      simpa only [unitAnnulusMovingIntersectionResidual, unitAnnulusIntersectionResidual,
        sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero, hdiff] using hzero
    exact sub_eq_zero.mpr (huniq z hz hroot)
  let v : Z → Vec d := a⁻¹ • (u₁-u₀)
  let g (p : ℝ × E) := P.graph (p.1/a, p.2)
  let D := affineIntersectionResidual F L u₀ v
  have ht' (t : ℝ) (ht : t ∈ Icc 0 a) : t/a ∈ Ioo (-1 : ℝ) 2 := by
    have h₀ := div_nonneg ht.1 ha
    have h₁ := (div_le_one ha').mpr ht.2
    exact ⟨by linarith only [h₀], by linarith only [h₁]⟩
  have hres (t : ℝ) (e : E) (z : X) :
      D ((t,e),z) = unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ (t/a) (e,z) :=
    scaledResidual_eq_moving i p₀ Θ T _ _ _ _ _ _
  have hfinal := hcomp F u₀ v g (S := ball e₀ s) (a := a) (γ := γ) (convex_ball _ _)
    ha ha₁ hγ hγ₁ (fun t ht e he => by
      let z := g (t,e)
      have htI := ht' t ht
      have hz := (P.root _ htI e he).1
      have hGq := hmap e he z hz
      obtain ⟨hF, hFJ⟩ := hmodel e he z hz
      have h₀ := hu₀.contDiffAt (hG.mem_nhds hGq)
      have hd := (hu₁.sub hu₀).contDiffAt (hG.mem_nhds hGq)
      have hP : ContDiffAt ℝ ∞ P.graph (t/a,e) :=
        P.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨htI,he⟩)
      have hlin : ContDiff ℝ ∞ (fun x : ℝ × E => (x.1/a,x.2)) :=
        (contDiff_fst.div_const _).prodMk contDiff_snd
      have hgAt : ContDiffAt ℝ ∞ g (t,e) := hP.comp (t,e) hlin.contDiffAt
      have hvAt : ContDiffAt ℝ ∞ v (L (e,z)) := by
        change ContDiffAt ℝ ∞ (fun w : Z => a⁻¹ • (u₁ w - u₀ w)) (L (e,z))
        exact hd.const_smul a⁻¹
      refine ⟨hgAt, hF, h₀, hvAt, ?_, ?_, hFJ,
        fun j hj => (hJ j hj _ hGq).1, ?_⟩
      · have hnear := (hlin.continuous.continuousAt (x := (t,e))).preimage_mem_nhds
          ((isOpen_Ioo.prod isOpen_ball).mem_nhds (show (t/a,e) ∈ Ioo (-1:ℝ) 2 ×ˢ ball e₀ s from ⟨htI,he⟩))
        filter_upwards [hnear] with p hp
        exact (hres p.1 p.2 _).trans (P.root _ hp.1 _ hp.2).2.1
      · let J := fderiv ℝ (fun x => unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ (t/a) (e,x)) z
        obtain ⟨hInv, hBound⟩ := P.inverse_bound _ htI e (heBox he) z (hzBox hz)
        have heq : (fun x => D ((t,e),x)) = fun x =>
            unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ (t/a) (e,x) := funext (hres t e)
        intro w
        change ‖w‖ ≤ K * ‖fderiv ℝ (fun x => D ((t,e),x)) z w‖
        rw [heq]
        calc
          ‖w‖ = ‖J.inverse (J w)‖ := by rw [hInv.inverse_apply_self]
          _ ≤ ‖J.inverse‖ * ‖J w‖ := J.inverse.le_opNorm _
          _ ≤ K * ‖J w‖ := mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
      · intro j hj
        have hdj : ContDiffAt ℝ (j : ℕ) (u₁-u₀) (L (e,z)) := hd.of_le (by simp)
        change ‖iteratedFDeriv ℝ j (a⁻¹ • (u₁-u₀)) (L (e,z))‖ ≤ H
        rw [iteratedFDeriv_const_smul_apply (a := a⁻¹) hdj, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ha)]
        calc
          _ ≤ a⁻¹ * (H*a) := mul_le_mul_of_nonneg_left (hJ j hj _ hGq).2 (inv_nonneg.mpr ha)
          _ = H := by field_simp)
  simpa only [g, div_self ha'.ne', zero_div] using hfinal

end

end Schauder.Analyticity
