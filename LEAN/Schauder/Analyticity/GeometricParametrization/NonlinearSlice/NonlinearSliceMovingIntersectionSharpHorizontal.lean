import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpPath

/-! # Sharp comparison measured on the horizontal input charts

A horizontal perturbation enters the residual by evaluation at one fixed linear map. The
interpolated residual inherits its finite Hölder bound from the model and the two endpoint
parametrizations. The endpoint difference is measured on the same larger horizontal domain.
-/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem holder_on_subset {f : E → Y} {m : ℕ} {S T : Set E} {γ M : ℝ}
    (h : HorizontalHolderBound T f m γ M) (hs : S ⊆ T) : HorizontalHolderBound S f m γ M :=
  ⟨fun i hi p hp ↦ h.1 i hi p (hs hp), fun p hp q hq ↦ h.2 p (hs hp) q (hs hq)⟩

private theorem holder_add {S : Set E} {f g : E → Y} {m : ℕ} {γ B D : ℝ}
    (hf : ∀ p ∈ S, ContDiffAt ℝ m f p) (hg : ∀ p ∈ S, ContDiffAt ℝ m g p)
    (hF : HorizontalHolderBound S f m γ B) (hG : HorizontalHolderBound S g m γ D) :
    HorizontalHolderBound S (f + g) m γ (B + D) := by
  refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [iteratedFDeriv_add_apply ((hf p hp).of_le (Nat.cast_le.mpr hj))
      ((hg p hp).of_le (Nat.cast_le.mpr hj))]
    exact (norm_add_le ..).trans (add_le_add (hF.1 j hj p hp) (hG.1 j hj p hp))
  · rw [iteratedFDeriv_add_apply (hf p hp) (hg p hp), iteratedFDeriv_add_apply (hf q hq) (hg q hq),
      add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hF.2 p hp q hq) (hG.2 p hp q hq))

private theorem holder_smul {S : Set E} {f : E → Y} {m : ℕ} {γ B : ℝ}
    (hf : ∀ p ∈ S, ContDiffAt ℝ m f p) (hF : HorizontalHolderBound S f m γ B) (a : ℝ) :
    HorizontalHolderBound S (a • f) m γ (|a| * B) := by
  refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [iteratedFDeriv_const_smul_apply ((hf p hp).of_le (Nat.cast_le.mpr hj)), norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hF.1 j hj p hp) (abs_nonneg _)
  · rw [iteratedFDeriv_const_smul_apply (hf p hp), iteratedFDeriv_const_smul_apply (hf q hq),
      ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.2 p hp q hq) (abs_nonneg _)

/-- The spatially frozen affine residual has a common finite Hölder bound on a convex box.
The larger horizontal domain need only contain the image of the box. -/
theorem exists_horizontalAffineResidual_holderBound (L : E →L[ℝ] X) (n : ℕ)
    (M H : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {U : Set E} {V : Set X} {F : E → Y} {u₀ u₁ : X → Y} {γ t : ℝ},
      Convex ℝ U → MapsTo L U V → 0 ≤ γ → γ ≤ 1 → t ∈ Icc (0 : ℝ) 1 →
      (∀ p ∈ U, ContDiffAt ℝ n F p) → HorizontalHolderBound U F n γ M →
      (∀ p ∈ V, ContDiffAt ℝ n u₀ p) → (∀ p ∈ V, ContDiffAt ℝ n u₁ p) →
      HorizontalHolderBound V u₀ n γ H → HorizontalHolderBound V u₁ n γ H →
      HorizontalHolderBound U (F + ((1 - t) • (u₀ ∘ L) + t • (u₁ ∘ L))) n γ D := by
  let B := max 1 ‖L‖
  obtain ⟨C, hC, hcomp⟩ := exists_composition_holderBound (E := E) (X := X) (Y := Y)
    n B (le_max_left ..)
  refine ⟨M + C * H, by positivity, ?_⟩
  intro U V F u₀ u₁ γ t hU hmap hγ hγ₁ ht hF hFJ hu₀ hu₁ h₀ h₁
  let S := L '' U
  have hS : Convex ℝ S := hU.linear_image L.toLinearMap
  have hsub : S ⊆ V := hmap.image_subset
  have hjet (j : ℕ) (hj : 1 ≤ j) (_ : j ≤ n + 1) (p : E) (_ : p ∈ U) :
      ‖iteratedFDeriv ℝ j L p‖ ≤ B := by
    rcases hj.eq_or_lt with rfl | hj
    · rw [norm_iteratedFDeriv_one, L.fderiv]
      exact le_max_right ..
    · rw [iteratedFDeriv_linear_of_two_le L p hj, norm_zero]
      exact zero_le_one.trans (le_max_left ..)
  have hL (f : X → Y) (hs : ∀ p ∈ V, ContDiffAt ℝ n f p) (h : HorizontalHolderBound V f n γ H) :
      HorizontalHolderBound U (f ∘ L) n γ (C * H) :=
    hcomp hU hS (mapsTo_image L U) hH hγ hγ₁ (fun p hp ↦ hs p (hsub hp))
      (fun _ _ ↦ L.contDiff.contDiffAt) hjet (holder_on_subset h hsub)
  have h₀s (p : E) (hp : p ∈ U) := (hu₀ _ (hmap hp)).comp p L.contDiff.contDiffAt
  have h₁s (p : E) (hp : p ∈ U) := (hu₁ _ (hmap hp)).comp p L.contDiff.contDiffAt
  have hw := holder_add (fun p hp ↦ (h₀s p hp).const_smul (1-t))
    (fun p hp ↦ (h₁s p hp).const_smul t) (holder_smul h₀s (hL _ hu₀ h₀) (1-t))
    (holder_smul h₁s (hL _ hu₁ h₁) t)
  have h := holder_add hF (fun p hp ↦ ((h₀s p hp).const_smul (1-t)).add ((h₁s p hp).const_smul t)) hFJ hw
  rwa [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, ← add_mul, sub_add_cancel, one_mul] at h

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- The sharp spatial estimate for the actual first intersection, with the right-hand side
measured on the original horizontal domain. At target order `m` (the manuscript's `N-1`)
the model and the endpoint horizontal maps only require quantitative `C^{m+1,γ}` bounds.
The interpolation and the implicit change of observation point retain the same exponent. -/
theorem exists_unitAnnulusMovingIntersectionSharpBound
    (i : Fin A.count) (p₀ : Vec l) (m : ℕ) (M H K : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : W → Vec d) (e₀ : E) (z₀ : X) (s R ρ γ ε : ℝ) (V : Set W),
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε → IsOpen V →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      let U := ball e₀ s ×ˢ ball z₀ R
      let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : W → Vec d)
      MapsTo (unitAnnulusHorizontalArgsL A i p₀) U V →
      (∀ p ∈ U, ContDiffAt ℝ (m + 1 : ℕ) F p) → HorizontalHolderBound U F (m + 1) γ M →
      ContDiffOn ℝ (m + 1 : ℕ) u₀ V → ContDiffOn ℝ (m + 1 : ℕ) u₁ V →
      HorizontalHolderBound V u₀ (m + 1) γ H → HorizontalHolderBound V u₁ (m + 1) γ H →
      HorizontalHolderBound V (u₁ - u₀) (m + 1) γ ε →
      HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (1, e) - P.graph (0, e)) m γ (C * ε) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let W := ℝ × Vec l × Vec n
  let L : E × X →L[ℝ] W := unitAnnulusHorizontalArgsL A i p₀
  obtain ⟨M₁, hM₁, hres⟩ := exists_horizontalAffineResidual_holderBound (Y := Vec d) L
    (m + 1) M H hM hH
  obtain ⟨C, hC, hsharp⟩ := exists_unitAnnulusMovingIntersectionSharpBound_of_finite_residual
    (B := B) (n := n) i p₀ m M₁ K hM₁ hK
  refine ⟨C * 2, by positivity, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ γ ε V hγ hγ₁ hε hV P hE hX U F hmap hF hFJ hu₀ hu₁ h₀ h₁ hδ
  let V' := L '' U
  have hU : Convex ℝ U := (convex_ball e₀ s).prod (convex_ball z₀ R)
  have hV' : Convex ℝ V' := hU.linear_image L.toLinearMap
  have hq : V' ⊆ V := hmap.image_subset
  have hδs (p : W) (hp : p ∈ V') : ContDiffAt ℝ (m + 1 : ℕ) (u₁ - u₀) p :=
    (hu₁.sub hu₀).contDiffAt (hV.mem_nhds (hq hp))
  have hδlow : HorizontalHolderBound V' (u₁ - u₀) m γ (2 * ε) := by
    refine ⟨fun j hj p hp ↦ (hδ.1 j (by omega) p (hq hp)).trans (by linarith), ?_⟩
    intro p hp q hq'
    exact norm_jet_sub_le_of_succ hV' hδs hε hγ hγ₁
      (fun x hx ↦ hδ.1 m (by omega) x (hq hx))
      (fun x hx ↦ hδ.1 (m+1) le_rfl x (hq hx)) hp hq'
  rw [mul_assoc]
  apply hsharp Θ T u₀ u₁ e₀ z₀ s R ρ γ (2 * ε) V' hγ hγ₁ (by positivity) P hE hX
    (mapsTo_image L U) ?_ (fun p hp ↦ (hδs p hp).of_le (Nat.cast_le.mpr (Nat.le_succ m))) hδlow
  intro t ht
  have heq : unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t =
      F + ((1-t) • (u₀ ∘ L) + t • (u₁ ∘ L)) := by
    funext w
    exact unitAnnulusIntersectionResidual_eq_model_add A i p₀ Θ T _ w
  rw [heq]
  refine ⟨fun p hp ↦ ?_, hres hU hmap hγ hγ₁ ht hF hFJ
    (fun z hz ↦ hu₀.contDiffAt (hV.mem_nhds hz)) (fun z hz ↦ hu₁.contDiffAt (hV.mem_nhds hz)) h₀ h₁⟩
  exact (hF p hp).add ((((hu₀.contDiffAt (hV.mem_nhds (hmap hp))).comp p
    L.contDiff.contDiffAt).const_smul (1-t)).add
    (((hu₁.contDiffAt (hV.mem_nhds (hmap hp))).comp p L.contDiff.contDiffAt).const_smul t))

end

end Schauder.Analyticity
