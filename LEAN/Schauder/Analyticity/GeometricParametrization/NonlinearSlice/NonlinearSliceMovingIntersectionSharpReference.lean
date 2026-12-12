import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphHolderBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpHorizontal

/-! # Sharp bounds on the reference intersection and its endpoint variation -/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 850000 in
/-- The actual implicit reference graph is bounded at the full input order `m+1`, and
the difference of the two actual endpoint graphs is linear in the difference of the raw
horizontal maps at order `m`. The same finite input norms control both conclusions. -/
theorem exists_unitAnnulusMovingIntersectionSharpReferenceBounds
    (i : Fin A.count) (p₀ : Vec l) (m : ℕ) (M H K V₀ : ℝ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) (hV₀ : 0 ≤ V₀) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    ∃ C₀ Cδ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cδ ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : W → Vec d) (e₀ : E) (z₀ : X) (s R ρ γ ε : ℝ) (V : Set W),
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε → IsOpen V → ‖z₀‖ + R ≤ V₀ →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      let U := ball e₀ s ×ˢ ball z₀ R
      let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : W → Vec d)
      MapsTo (unitAnnulusHorizontalArgsL A i p₀) U V →
      (∀ p ∈ U, ContDiffAt ℝ (m+1 : ℕ) F p) → HorizontalHolderBound U F (m+1) γ M →
      ContDiffOn ℝ (m+1 : ℕ) u₀ V → ContDiffOn ℝ (m+1 : ℕ) u₁ V →
      HorizontalHolderBound V u₀ (m+1) γ H → HorizontalHolderBound V u₁ (m+1) γ H →
      HorizontalHolderBound V (u₁ - u₀) (m+1) γ ε →
      HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (0,e)) (m+1) γ C₀ ∧
      HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (1,e) - P.graph (0,e)) m γ (Cδ * ε) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let W := ℝ × Vec l × Vec n
  let Pj : E × X →L[ℝ] W := unitAnnulusHorizontalArgsL A i p₀
  obtain ⟨D, hD, hraw⟩ := exists_horizontalAffineResidual_holderBound (Y := Vec d) Pj (m+1) M H hM hH
  obtain ⟨C₀, hC₀, href⟩ := exists_implicitGraph_holderBound_finite (E := E) (X := X) (Y := Vec d)
    m D K V₀ hD hK hV₀
  obtain ⟨Cδ, hCδ, hdiff⟩ := exists_unitAnnulusMovingIntersectionSharpBound (B := B) (n := n)
    (A := A) i p₀ m M H K hM hH hK
  refine ⟨C₀, Cδ, hC₀, hCδ, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε hV hRg P heBox hzBox U F hmap hF hFJ
    hu₀ hu₁ h₀ h₁ hδ
  refine ⟨?_, hdiff Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε hV P heBox hzBox
    hmap hF hFJ hu₀ hu₁ h₀ h₁ hδ⟩
  let S := ball e₀ s
  let z (e : E) := P.graph (0,e)
  let R₀ := unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ 0
  have ht : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have hc : Convex ℝ U := (convex_ball e₀ s).prod (convex_ball z₀ R)
  have hz (e : E) (he : e ∈ S) : z e ∈ ball z₀ R := (P.root 0 ht e he).1
  have hg (e : E) (he : e ∈ S) : (e, z e) ∈ U := ⟨he, hz e he⟩
  have heq : R₀ = F + ((1-(0:ℝ)) • (u₀ ∘ Pj) + (0:ℝ) • (u₁ ∘ Pj)) := by
    funext w
    exact unitAnnulusIntersectionResidual_eq_model_add A i p₀ Θ T _ w
  have heq₀ : R₀ = F + u₀ ∘ Pj := by simpa only [sub_zero, one_smul, zero_smul, add_zero] using heq
  have hu (p : E × X) (hp : p ∈ U) : ContDiffAt ℝ (m+1 : ℕ) R₀ p := by
    rw [heq₀]
    exact (hF p hp).add ((hu₀.contDiffAt (hV.mem_nhds (hmap hp))).comp p Pj.contDiff.contDiffAt)
  have hRJ : HorizontalHolderBound U R₀ (m+1) γ D := by
    rw [heq]
    exact hraw hc hmap hγ hγ₁ (left_mem_Icc.mpr zero_le_one) hF hFJ
      (fun p hp ↦ hu₀.contDiffAt (hV.mem_nhds hp)) (fun p hp ↦ hu₁.contDiffAt (hV.mem_nhds hp)) h₀ h₁
  refine href (S := S) (U := U) (F := R₀) (g := z) isOpen_ball (convex_ball _ _) hc
    (fun e he ↦ hg e he) hγ hγ₁ hu hRJ ?_ (fun e he ↦ (P.root 0 ht e he).2.1) ?_ ?_
  · intro e he
    have h : ContDiffAt ℝ ∞ P.graph ((0 : ℝ), e) :=
      P.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht, he⟩)
    exact (h.comp e (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  · intro e he w
    let J := fderiv ℝ (fun v ↦ R₀ (e,v)) (z e)
    have hJ : J = (fderiv ℝ R₀ (e,z e)).comp (inr ℝ E X) :=
      (((hu _ (hg e he)).differentiableAt (by simp)).hasFDerivAt.comp (z e)
        (hasFDerivAt_prodMk_right e (z e))).fderiv
    obtain ⟨hInv, hb⟩ := P.inverse_bound 0 ht e (heBox he) (z e) (hzBox (hz e he))
    change J.IsInvertible at hInv
    change ‖J.inverse‖ ≤ K at hb
    change ‖w‖ ≤ K * ‖((fderiv ℝ R₀ (e,z e)).comp (inr ℝ E X)) w‖
    rw [← hJ]
    calc
      ‖w‖ = ‖J.inverse (J w)‖ := by rw [hInv.inverse_apply_self]
      _ ≤ ‖J.inverse‖ * ‖J w‖ := J.inverse.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · intro e he
    have hb := (mem_ball.mp (hz e he)).le
    rw [dist_eq_norm] at hb
    calc
      ‖z e‖ = ‖(z e - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z e - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ V₀ := by linarith

end Schauder.Analyticity
