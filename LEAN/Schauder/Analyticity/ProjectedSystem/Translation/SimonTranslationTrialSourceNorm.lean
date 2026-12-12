import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

/-! # Size and difference estimates in the actual mixed seminorms -/
namespace Schauder.Analyticity

open scoped ENNReal NNReal
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}

open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

/-- Pass from finite ball bounds to the quadratic and two-trial inequalities
in the extended seminorms, including at zero seminorm. -/
theorem source_estimates_of_mixedBallBounds
    {Trial E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {R : ℝ}
    (size : Trial → ℝ≥0∞) (difference : Trial → Trial → ℝ≥0∞)
    (difference_self : ∀ T, difference T T = 0) (Q : Trial → Point n → E)
    (C δ : ℝ≥0) (hC : 0 < C)
    (h : ∀ (T S : Trial) (B Δ : ℝ≥0), B < δ →
      size T ≤ (B : ℝ≥0∞) → size S ≤ (B : ℝ≥0∞) → difference T S ≤ (Δ : ℝ≥0∞) →
      cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞)^2 ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞) * (Δ : ℝ≥0∞))
    (T S : Trial) (hT : size T < (δ : ℝ≥0∞)) (hS : size S < (δ : ℝ≥0∞)) :
    cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (size T)^2 ∧
    cylHolder α R (fun p => Q T p - Q S p) ≤
      (C : ℝ≥0∞) * (size T + size S) * difference T S := by
  let x := (size T).toNNReal
  let y := (size S).toNNReal
  have hx : (x : ℝ≥0∞) = size T := ENNReal.coe_toNNReal (hT.trans ENNReal.coe_lt_top).ne
  have hy : (y : ℝ≥0∞) = size S := ENNReal.coe_toNNReal (hS.trans ENNReal.coe_lt_top).ne
  have hxδ : x < δ := ENNReal.coe_lt_coe.mp (hx.trans_lt hT)
  have hyδ : y < δ := ENNReal.coe_lt_coe.mp (hy.trans_lt hS)
  have hTsize := (h T T x 0 hxδ hx.ge hx.ge (by simp [difference_self])).1
  have hSsize := (h S S y 0 hyδ hy.ge hy.ge (by simp [difference_self])).1
  rw [← hx,← hy]
  refine ⟨hTsize,?_⟩
  by_cases hd : difference T S = ⊤
  · by_cases hz : (x : ℝ≥0∞) + y = 0
    · obtain ⟨hx₀,hy₀⟩ := add_eq_zero.mp hz
      have hzT : cylHolder α R (Q T) ≤ ENNReal.ofReal 0 := by simpa [hx₀] using hTsize
      have hzS : cylHolder α R (Q S) ≤ ENNReal.ofReal 0 := by simpa [hy₀] using hSsize
      have hqt {p : Point n} (hp : p ∈ cylinder n R) : Q T p = 0 :=
        norm_eq_zero.mp (le_antisymm (norm_le_of_tripleHolder hp le_rfl hzT) (norm_nonneg _))
      have hqs {p : Point n} (hp : p ∈ cylinder n R) : Q S p = 0 :=
        norm_eq_zero.mp (le_antisymm (norm_le_of_tripleHolder hp le_rfl hzS) (norm_nonneg _))
      rw [cylHolder_congr α R (v := fun _ => (0 : E)) (fun _ hp => by rw [hqt hp,hqs hp,sub_self])]
      simp [cylHolder,cylSup]
    · have hn : (C : ℝ≥0∞) * ((x : ℝ≥0∞) + y) ≠ 0 := mul_ne_zero (by exact_mod_cast hC.ne') hz
      simp [hd,ENNReal.mul_top,hn]
  · let z := (difference T S).toNNReal
    have he : (z : ℝ≥0∞) = difference T S := ENNReal.coe_toNNReal hd
    have hb : max x y < δ := max_lt hxδ hyδ
    have ht : size T ≤ ((max x y : ℝ≥0) : ℝ≥0∞) := hx.ge.trans (by exact_mod_cast le_max_left x y)
    have hs' : size S ≤ ((max x y : ℝ≥0) : ℝ≥0∞) := hy.ge.trans (by exact_mod_cast le_max_right x y)
    have hh := (h T S _ z hb ht hs' he.ge).2
    rw [← he]
    apply hh.trans
    gcongr
    exact_mod_cast (max_le le_self_add le_add_self : max x y ≤ x+y)

/-- Pass from finite ball bounds to the quadratic and two-trial inequalities
in the extended seminorms. This includes trials at zero seminorm. -/
theorem SimonTranslationTrial.source_estimates_of_ball_bounds
    {E : Type*} [NormedAddCommGroup E] {s : ℕ} {α : ℝ≥0} {R : ℝ}
    (Q : SimonTranslationTrial A hs k n R → Point n → E)
    (C δ : ℝ≥0) (hC : 0 < C)
    (h : ∀ (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0), B < δ →
      T.mixedSeminorm s α ≤ (B : ℝ≥0∞) → S.mixedSeminorm s α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S s α ≤ (Δ : ℝ≥0∞) →
      cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞)^2 ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞) * (Δ : ℝ≥0∞))
    (T S : SimonTranslationTrial A hs k n R)
    (hT : T.mixedSeminorm s α < (δ : ℝ≥0∞)) (hS : S.mixedSeminorm s α < (δ : ℝ≥0∞)) :
    cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm s α)^2 ∧
    cylHolder α R (fun p => Q T p - Q S p) ≤
      (C : ℝ≥0∞) * (T.mixedSeminorm s α + S.mixedSeminorm s α) * T.mixedDifference S s α :=
  source_estimates_of_mixedBallBounds (fun W => W.mixedSeminorm s α)
    (fun W W' => W.mixedDifference W' s α) (fun W => W.mixedDifference_self s α)
    Q C δ hC h T S hT hS

end
end Schauder.Analyticity
