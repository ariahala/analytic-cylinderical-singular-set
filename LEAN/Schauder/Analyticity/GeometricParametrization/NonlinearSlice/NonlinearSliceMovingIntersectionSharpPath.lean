import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpEndpoints
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionPath
import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

/-! # Sharp Hölder comparison for the actual chart intersection

The path, the residual, its partial differential, and the horizontal evaluation point are those
of the unit-annulus intersection. Ordinary graph jets come from its undifferentiated zero
equation. The velocity identity and the endpoint theorem then retain the top Hölder exponent.
-/

namespace Schauder.Analyticity

open Filter Set Metric ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {E X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem linear_pos_jet_bound (L : E →L[ℝ] X) (j : ℕ) (hj : 1 ≤ j) (p : E) :
    ‖iteratedFDeriv ℝ j L p‖ ≤ ‖L‖ := by
  rcases hj.eq_or_lt with rfl | h
  · rw [norm_iteratedFDeriv_one, L.fderiv]
  · rw [iteratedFDeriv_linear_of_two_le L p h, norm_zero]
    exact norm_nonneg _

private theorem norm_graphJet_le {g : E → X} {p : E} {n j : ℕ} (hg : ContDiffAt ℝ n g p)
    (hj : 1 ≤ j) (hjn : j ≤ n) {B : ℝ} (h : ‖iteratedFDeriv ℝ j g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x ↦ (x, g x)) p‖ ≤ max 1 B := by
  rw [iteratedFDeriv_prodMk (f := fun x : E ↦ x) contDiffAt_id hg (Nat.cast_le.mpr hjn),
    ContinuousMultilinearMap.opNorm_prod]
  apply max_le_max _ h
  exact (linear_pos_jet_bound (ContinuousLinearMap.id ℝ E) j hj p).trans
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))

private theorem holderBound_restrict {U V : Set E} {f : E → X} {γ M : ℝ} {n : ℕ}
    (h : HorizontalHolderBound V f n γ M) (hUV : U ⊆ V) : HorizontalHolderBound U f n γ M :=
  ⟨fun j hj p hp ↦ h.1 j hj p (hUV hp), fun p hp q hq ↦ h.2 p (hUV hp) q (hUV hq)⟩

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- On the common parameter ball, the `C^{m,γ}` endpoint difference is controlled by the
horizontal perturbation. The forward residual at each time is measured in `C^{m+1,γ}` on
the parameter/unknown box. The coefficient is uniform over all paths satisfying these bounds. -/
theorem exists_unitAnnulusMovingIntersectionSharpBound_of_finite_residual
    (i : Fin A.count) (p₀ : Vec l) (m : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : W → Vec d) (e₀ : E) (z₀ : X) (s R ρ γ ε : ℝ) (V : Set W),
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      let U := ball e₀ s ×ˢ ball z₀ R
      MapsTo (unitAnnulusHorizontalArgsL A i p₀) U V →
      (∀ t ∈ Icc (0 : ℝ) 1, let F := unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t
        (∀ x ∈ U, ContDiffAt ℝ (m + 1 : ℕ) F x) ∧ HorizontalHolderBound U F (m + 1) γ M) →
      (∀ p ∈ V, ContDiffAt ℝ m (u₁ - u₀) p) → HorizontalHolderBound V (u₁ - u₀) m γ ε →
      HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (1, e) - P.graph (0, e)) m γ (C * ε) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let W := ℝ × Vec l × Vec n
  let L : E × X →L[ℝ] W := unitAnnulusHorizontalArgsL A i p₀
  let I := inr ℝ E X
  obtain ⟨B₁, hB₁, hgraph⟩ := exists_implicitGraph_jetBound_finite (E := E) (X := X) (Y := Vec d)
    (m + 1) M K hM hK
  obtain ⟨C, hC, hvel⟩ := exists_movingIntersectionVelocity_holderBound (E := E) (Y := Vec d)
    m K M (max 1 B₁) I L hK hM (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε P hE hX U hmap hF hδ hδJ
  let S := ball e₀ s
  let V' := L '' U
  have hS : Convex ℝ S := convex_ball _ _
  have hU : Convex ℝ U := hS.prod (convex_ball _ _)
  have hV' : Convex ℝ V' := hU.linear_image L.toLinearMap
  have hV'V : V' ⊆ V := hmap.image_subset
  have htime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (e : E) (he : e ∈ S) : ContDiffAt ℝ ∞ P.graph (t, e) :=
    P.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨htime ht, he⟩)
  apply horizontalHolderBound_sub_endpoints_of_velocity (fun t ht e he ↦ (hP t ht e he).of_le (by simp))
  intro t ht
  let F := unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t
  let z : E → X := fun e ↦ P.graph (t, e)
  let G : E → E × X := fun e ↦ (e, z e)
  have hz (e : E) (he : e ∈ S) : z e ∈ ball z₀ R := (P.root t (htime ht) e he).1
  have hGmap : MapsTo G S U := fun e he ↦ ⟨he, hz e he⟩
  obtain ⟨hFsm, hFJ⟩ := hF t ht
  have hzsm (e : E) (he : e ∈ S) : ContDiffAt ℝ ∞ z e :=
    (hP t ht e he).comp e (contDiffAt_const.prodMk contDiffAt_id)
  let J (e : E) := fderiv ℝ (fun v ↦ F (e, v)) (z e)
  have hJ (e : E) (he : e ∈ S) : J e = (fderiv ℝ F (G e)).comp I :=
    ((hFsm _ (hGmap he)).differentiableAt (by simp)).hasFDerivAt.comp (z e)
      (hasFDerivAt_prodMk_right e (z e)) |>.fderiv
  have hInv (e : E) (he : e ∈ S) : (J e).IsInvertible ∧ ‖(J e).inverse‖ ≤ K :=
    P.inverse_bound t (htime ht) e (hE he) (z e) (hX (hz e he))
  have hlower (e : E) (he : e ∈ S) (w : X) : ‖w‖ ≤ K * ‖((fderiv ℝ F (G e)).comp I) w‖ := by
    obtain ⟨hinv, hbound⟩ := hInv e he
    rw [← hJ e he]
    calc
      ‖w‖ = ‖(J e).inverse (J e w)‖ := by rw [hinv.inverse_apply_self]
      _ ≤ ‖(J e).inverse‖ * ‖J e w‖ := (J e).inverse.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  apply hvel hS hU hV' hGmap (fun e he ↦ ⟨G e, hGmap he, rfl⟩) hγ hγ₁ hε
    (fun p hp ↦ hFsm p hp) hFJ
    (fun p hp ↦ hδ p (hV'V hp)) (holderBound_restrict hδJ hV'V)
    (fun e he ↦ contDiffAt_id.prodMk ((hzsm e he).of_le (by simp))) ?_
    (fun e he ↦ contDiffAt_spatial_timeDerivative ((hP t ht e he).of_le (by simp))) ?_ hlower
  · intro j hj hjm e he
    apply norm_graphJet_le ((hzsm e he).of_le (by simp)) hj hjm
    apply hgraph F z e (hFsm _ (hGmap he)) ((hzsm e he).of_le (by simp))
    · filter_upwards [isOpen_ball.mem_nhds he] with q hq using (P.root t (htime ht) q hq).2.1
    · simpa only [norm_iteratedFDeriv_one] using hFJ.1 1 (by omega) _ (hGmap he)
    · exact hlower e he
    · exact fun k _ hk ↦ hFJ.1 k hk _ (hGmap he)
    · exact hj
    · exact hjm
  · intro e he
    filter_upwards [isOpen_ball.mem_nhds he] with q hq
    have hd := (P.velocity t (htime ht) q hq).1.deriv
    change deriv (fun σ ↦ P.graph (σ, q)) t = -((J q).inverse ((u₁ - u₀) (L (G q)))) at hd
    rw [← hJ q hq, hd, map_neg, (hInv q hq).1.self_apply_inverse]

set_option synthInstance.maxHeartbeats 100000 in
/-- The finite residual bound applies in particular to a smooth interpolated residual on
the chart, with the horizontal difference defined on an open set. -/
theorem exists_unitAnnulusMovingIntersectionSharpBound_of_residual
    (i : Fin A.count) (p₀ : Vec l) (m : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : W → Vec d) (e₀ : E) (z₀ : X) (s R ρ γ ε : ℝ) (V : Set W),
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε → IsOpen V →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      let U := ball e₀ s ×ˢ ball z₀ R
      MapsTo (unitAnnulusHorizontalArgsL A i p₀) U V →
      (∀ t ∈ Icc (0 : ℝ) 1, let F := unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t
        (∀ x ∈ U, ContDiffAt ℝ ∞ F x) ∧ HorizontalHolderBound U F (m + 1) γ M) →
      ContDiffOn ℝ m (u₁ - u₀) V → HorizontalHolderBound V (u₁ - u₀) m γ ε →
      HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (1, e) - P.graph (0, e)) m γ (C * ε) := by
  obtain ⟨C, hC, h⟩ := exists_unitAnnulusMovingIntersectionSharpBound_of_finite_residual
    (B := B) (n := n) i p₀ m M K hM hK
  refine ⟨C, hC, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε hV P hE hX U hmap hF hδ hδJ
  exact h Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε P hE hX hmap
    (fun t ht ↦ ⟨fun p hp ↦ ((hF t ht).1 p hp).of_le (by simp), (hF t ht).2⟩)
    (fun p hp ↦ hδ.contDiffAt (hV.mem_nhds hp)) hδJ

end

end Schauder.Analyticity
