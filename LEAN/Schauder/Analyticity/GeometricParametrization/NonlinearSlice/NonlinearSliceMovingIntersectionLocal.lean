import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceMovingIntersectionComparison

/-! # Uniform endpoint comparison on a fixed chart neighborhood -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology BigOperators

noncomputable section

private theorem exists_finite_jet_envelope {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {K U : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ M := by
  have hj (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ M := by
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j F)
      (fun x hx => ((hF.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
        (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousWithinAt)
    exact ⟨max 0 D, le_max_left _ _, fun x hx => (hD x hx).trans (le_max_right _ _)⟩
  intro m
  induction m with
  | zero =>
    obtain ⟨D,hD,h⟩ := hj 0
    exact ⟨D,hD,fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ h⟩
  | succ m ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨J,_,h'⟩ := hj (m+1)
    refine ⟨max D J, hD.trans (le_max_left _ _), fun j hle x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact (h' x hx).trans (le_max_right _ _)
    · exact (h j (by omega) x hx).trans (le_max_left _ _)

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [CompleteSpace B]

/-- A common neighborhood and a single pair of endpoint roots work at every
derivative order. The constants are chosen from the model and the input jet envelope
before the horizontal graphs and their difference scale are specified. -/
theorem exists_unitAnnulusMovingIntersectionComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    ∃ s R ρ ε K : ℝ, 0 < s ∧ 0 < R ∧ 0 < ρ ∧ 0 < ε ∧ 0 < K ∧
      (∀ e ∈ ball e₀ s, ∀ z ∈ ball z₀ R, z ∈ ball z₀ Rmax ∧
        0 < z.1 ∧ z.2.1 ∈ (A.param i).source ∧ (z.1,z.2.1,e.2.2.2) ∈ G) ∧
      ∀ H : ℕ → ℝ, (∀ j, 0 ≤ H j) → ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (u₀ u₁ : ℝ × Vec l × Vec n → Vec d) (a : ℝ), 0 ≤ a → a ≤ 1 →
        ContDiffOn ℝ ∞ u₀ G → ContDiffOn ℝ ∞ u₁ G →
        (∀ w ∈ G, ‖u₀ w‖ ≤ ε ∧ ‖fderiv ℝ u₀ w‖ ≤ ε) →
        (∀ w ∈ G, ‖u₁ w‖ ≤ ε ∧ ‖fderiv ℝ u₁ w‖ ≤ ε) →
        (∀ j, ∀ w ∈ G, ‖iteratedFDeriv ℝ j u₀ w‖ ≤ H j ∧
          ‖iteratedFDeriv ℝ j (u₁-u₀) w‖ ≤ H j * a) →
        ∃ P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K,
          ∀ N γ, 0 ≤ γ → γ ≤ 1 → HorizontalHolderBound (ball e₀ s)
            (fun e => P.graph (1,e) - P.graph (0,e)) N γ (C N*a) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
  obtain ⟨W,s,R,ρ,ε,K,hW,hF,hs,hR,hρ,hε,hK,hbox,he',hz',hdom,hpath⟩ :=
    exists_unitAnnulusMovingIntersectionPath A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T hU h0 hΘ hT
      hΘ₀ hT₀ hG hG₀ Rmax hRmax
  have heBox : ball e₀ s ⊆ closedBall e₀ ρ :=
    he'.trans (closedBall_subset_closedBall (half_le_self hρ.le))
  have hzBox : ball z₀ R ⊆ closedBall z₀ ρ :=
    hz'.trans (closedBall_subset_closedBall (half_le_self hρ.le))
  have hloc (e : E) (he : e ∈ ball e₀ s) (z : X) (hz : z ∈ ball z₀ R) :=
    hdom (e,z) (hbox ⟨heBox he,hzBox hz⟩)
  refine ⟨s,R,ρ,ε,K,hs,hR,hρ,hε,hK,hloc,?_⟩
  intro H hH
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  have hcompact := (isCompact_closedBall e₀ ρ).prod (isCompact_closedBall z₀ ρ)
  choose M hM hMJ using exists_finite_jet_envelope hcompact hbox hW hF
  let L (N : ℕ) := ∑ j ∈ Finset.range (N+3), H j
  have hL (N : ℕ) : 0 ≤ L N := Finset.sum_nonneg (fun j _ => hH j)
  have hHL {j N : ℕ} (hj : j ≤ N+2) : H j ≤ L N :=
    Finset.single_le_sum (fun k _ => hH k) (Finset.mem_range.mpr (by omega))
  choose C hC hstep using fun N => exists_unitAnnulusPathEndpointBound (B := B) (n := n)
    (A := A) i p₀ N (M (N+2)) (L N) K (hM _) (hL N) hK.le
  refine ⟨C,hC,?_⟩
  intro u₀ u₁ a ha ha' hu₀ hu₁ hb₀ hb₁ hJ
  obtain ⟨P⟩ := hpath u₀ u₁ hu₀ hu₁ hb₀ hb₁
  refine ⟨P,fun N γ hγ hγ' => hstep N Θ T u₀ u₁ e₀ z₀ s R ρ a γ G ha ha' hγ hγ' hG P
    heBox hzBox (fun e he z hz => (hloc e he z hz).2.2.2) ?_ hu₀ hu₁ ?_⟩
  · dsimp only
    intro e he z hz
    have hq : (e,z) ∈ closedBall e₀ ρ ×ˢ closedBall z₀ ρ := ⟨heBox he,hzBox hz⟩
    exact ⟨hF.contDiffAt (hW.mem_nhds (hbox hq)),fun j hj => hMJ _ j hj _ hq⟩
  · intro j hj w hw
    exact ⟨((hJ j w hw).1).trans (hHL hj),((hJ j w hw).2).trans
      (mul_le_mul_of_nonneg_right (hHL hj) ha)⟩

end

end Schauder.Analyticity
