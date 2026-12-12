import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import Mathlib.Tactic

/-! Lower-order interpolation for the localization in Proposition 4.4. -/

namespace Schauder

open Metric
open scoped NNReal

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
/-- Combine a Lipschitz bound at distances at most `h` with a diameter bound at larger
distances. The two bounds use the same Hölder constant. -/
private theorem holderOnWith_of_lipschitz_and_diameter {s : Set V} {f : V → F}
    {α K : ℝ≥0} {h L D : ℝ} (hα : α ≤ 1) (hh : 0 < h) (hL : 0 ≤ L)
    (hnear : L * h ^ (1 - (α : ℝ)) ≤ K)
    (hfar : D ≤ K * h ^ (α : ℝ))
    (hlip : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) :
    HolderOnWith K α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  by_cases hd : dist x y ≤ h
  · have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    have hpow := Real.rpow_le_rpow dist_nonneg hd (sub_nonneg.mpr hα')
    calc
      dist (f x) (f y) ≤ L * dist x y := hlip x hx y hy
      _ = L * dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.mpr hα')
          α.coe_nonneg, sub_add_cancel, Real.rpow_one]
      _ ≤ L * h ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hL) (by positivity)
      _ ≤ K * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_right hnear (by positivity)
  · exact (hdiam x hx y hy).trans (hfar.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hh.le (le_of_lt (lt_of_not_ge hd)) α.coe_nonneg) K.coe_nonneg))

/-- On nested balls, a second-derivative supremum and a zeroth-order supremum control
the lower-order Hölder norms. The free increment `h` makes the second-derivative coefficient
small at a polynomial cost in the coefficient of the zeroth-order term. The formula is
independent of the target space. -/
theorem superlinear_lower_order_interpolation {x₀ : V} {r R h M N : ℝ} {α : ℝ≥0}
    {u : V → F} (hα : α ≤ 1) (hh : 0 < h) (hh₁ : h ≤ 1) (hgap : r + h ≤ R)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huM : ∀ x ∈ ball x₀ R, ‖u x‖ ≤ M)
    (huN : ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N) :
    let K : ℝ≥0 := (12 * M / h ^ 2 + 3 * h ^ (1 - (α : ℝ)) * N).toNNReal
    (∀ x ∈ ball x₀ r, ‖u x‖ ≤ K ∧ ‖fderiv ℝ u x‖ ≤ K) ∧
      HolderOnWith K α u (ball x₀ r) ∧ HolderOnWith K α (fderiv ℝ u) (ball x₀ r) := by
  let P : ℝ := h ^ (1 - (α : ℝ))
  let Q : ℝ := 12 * M / h ^ 2 + 3 * P * N
  have hP0 : 0 ≤ P := Real.rpow_nonneg hh.le _
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  change (∀ x ∈ ball x₀ r, ‖u x‖ ≤ Q.toNNReal ∧ ‖fderiv ℝ u x‖ ≤ Q.toNNReal) ∧
    HolderOnWith Q.toNNReal α u (ball x₀ r) ∧ HolderOnWith Q.toNNReal α (fderiv ℝ u) (ball x₀ r)
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have hPu : P ≤ 1 := Real.rpow_le_one hh.le hh₁ (sub_nonneg.mpr hα')
  have hrt : r ≤ R := by linarith
  have hsub : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrt
  have hdiff (x : V) (hx : x ∈ ball x₀ R) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hDdiff (x : V) (hx : x ∈ ball x₀ R) : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hDlip : LipschitzOnWith N.toNNReal (fderiv ℝ u) (ball x₀ R) :=
    (convex_ball x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le hDdiff fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hN,
        ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact huN x hx
  let G : ℝ := 4 * M / h + N * h
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have huG (x : V) (hx : x ∈ ball x₀ r) : ‖fderiv ℝ u x‖ ≤ G := by
    have hxsub : ball x h ⊆ ball x₀ R := fun y hy => by
      apply mem_ball.mpr
      have hyx := mem_ball.mp hy
      have hxx₀ := mem_ball.mp hx
      linarith only [dist_triangle y x x₀, hyx, hxx₀, hgap]
    have h := (hDlip.holderOnWith.mono hxsub).norm_le_of_hasFDerivWithinAt_ball
      (fun y hy => (hdiff y (hxsub hy)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => huM y (hxsub hy)) hh
    simpa [G, Real.coe_toNNReal _ hN] using h
  have hUlip : LipschitzOnWith G.toNNReal u (ball x₀ r) :=
    (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le (fun x hx => hdiff x (hsub hx))
      fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hG0]
        exact huG x hx
  have hMleG : M ≤ G := by
    have h : M ≤ 4 * M / h := (le_div_iff₀ hh).mpr
      ((mul_le_of_le_one_right hM hh₁).trans (by linarith))
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hN hh.le))
  let W : ℝ := h ^ (α : ℝ)
  have hW0 : 0 ≤ W := Real.rpow_nonneg hh.le _
  have hW1 : W ≤ 1 := Real.rpow_le_one hh.le hh₁ α.coe_nonneg
  have hhW : h ≤ W := by
    simpa [W] using Real.rpow_le_rpow_of_exponent_ge hh hh₁ hα'
  have hPW : P * W = h := by
    dsimp [P, W]
    rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
  have hmw : 8 * M / h ≤ 12 * M / h ^ 2 * W := by
    calc
      8 * M / h = 8 * M / h ^ 2 * h := by field_simp
      _ ≤ 8 * M / h ^ 2 * W :=
        mul_le_mul_of_nonneg_left hhW (by positivity)
      _ ≤ 12 * M / h ^ 2 * W := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (sq_nonneg h)) hW0
  have h2G : 2 * G ≤ Q * W := by
    dsimp only [G, Q]
    rw [add_mul, mul_right_comm (3 * P) N, mul_assoc 3 P W, hPW]
    calc
      _ = 8 * M / h + 2 * (h * N) := by ring
      _ ≤ _ := add_le_add hmw (by nlinarith only [mul_nonneg hh.le hN])
  have hGleQ : G ≤ Q := by
    calc
      G ≤ 2 * G := by linarith
      _ ≤ Q * W := h2G
      _ ≤ Q := mul_le_of_le_one_right hQ0 hW1
  have hNnear : N * P ≤ Q := by
    dsimp only [Q]
    nlinarith only [mul_nonneg hN hP0, show 0 ≤ 12 * M / h ^ 2 by positivity]
  have hK := Real.coe_toNNReal Q hQ0
  refine ⟨fun x hx => ⟨(huM x (hsub hx)).trans (hMleG.trans (by rwa [hK])),
      (huG x hx).trans (by rwa [hK])⟩, ?_, ?_⟩
  · refine holderOnWith_of_lipschitz_and_diameter (h := h) (L := G) (D := 2 * M) hα hh hG0
      ?_ ?_ ?_ ?_
    · rw [hK]
      exact (mul_le_of_le_one_right hG0 hPu).trans hGleQ
    · rw [hK]
      exact (mul_le_mul_of_nonneg_left hMleG (by norm_num)).trans h2G
    · intro x hx y hy
      simpa only [Real.coe_toNNReal _ hG0] using hUlip.dist_le_mul x hx y hy
    · intro x hx y hy
      exact (dist_le_norm_add_norm _ _).trans (by linarith [huM x (hsub hx), huM y (hsub hy)])
  · refine holderOnWith_of_lipschitz_and_diameter (h := h) (L := N) (D := 2 * G) hα hh hN
      ?_ ?_ ?_ ?_
    · rwa [hK]
    · rwa [hK]
    · intro x hx y hy
      simpa only [Real.coe_toNNReal _ hN] using hDlip.dist_le_mul x (hsub hx) y (hsub hy)
    · intro x hx y hy
      exact (dist_le_norm_add_norm _ _).trans (by linarith [huG x hx, huG y hy])

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

private theorem iteratedFDeriv_two_pair_eq {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    iteratedFDeriv ℝ 2 u x ![v, w] = fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, TauCeti.fderiv_clm_apply_const_apply hdu]
  simp

/-- Bounds on second directional derivatives in an orthonormal basis give a
Hessian operator-norm bound with a constant depending only on the base dimension. -/
theorem superlinear_norm_hessian_le_of_coordinate_bounds (e : OrthonormalBasis ι ℝ E)
    {u : E → F} {x : E} {K : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hK : ∀ i j, ‖fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i)‖ ≤ K) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * K := by
  refine (iteratedFDeriv ℝ 2 u x).opNorm_le_card_sq_mul_of_norm_apply_le e fun i j => ?_
  rw [iteratedFDeriv_two_pair_eq hu]
  exact hK i j

/-- The same coordinate comparison controls the Hölder constant of the Hessian. -/
theorem superlinear_holderOnWith_hessian_of_coordinate_bounds (e : OrthonormalBasis ι ℝ E)
    {u : E → F} {s : Set E} {α K : ℝ≥0} (hu : ∀ x ∈ s, ContDiffAt ℝ 2 u x)
    (hK : ∀ i j, HolderOnWith K α (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i)) s) :
    HolderOnWith ((Fintype.card ι : ℝ≥0) ^ 2 * K) α (iteratedFDeriv ℝ 2 u) s := by
  refine HolderOnWith.of_apply_orthonormalBasis e fun i j => ?_
  exact (hK i j).congr fun x hx => (iteratedFDeriv_two_pair_eq (hu x hx) _ _).symm

end Hessian

/-- An interpolation step can absorb an arbitrary fixed polynomial loss from a cutoff.
The exponent and constant of the remaining zeroth-order term are chosen before
the gap and the two size bounds. -/
theorem exists_superlinear_interpolation_step {α : ℝ≥0} (hα : α < 1)
    {A η p : ℝ} (hA : 0 < A) (hη : 0 < η) (hp : 0 ≤ p) :
    ∃ q C : ℝ, 0 < q ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ h : ℝ, 0 < h ∧ h ≤ d ∧
        ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
          A * d ^ (-p) * (12 * M / h ^ 2 + 3 * h ^ (1 - (α : ℝ)) * N) ≤
            η * N + C * d ^ (-q) * M := by
  let β : ℝ := 1 - (α : ℝ)
  have hβ : 0 < β := sub_pos.mpr (by exact_mod_cast hα)
  let s : ℝ := 1 + p / β
  have hs : 1 ≤ s := le_add_of_nonneg_right (div_nonneg hp hβ.le)
  obtain ⟨κ, hκ, hκ₁, hκβ⟩ := Real.exists_pos_le_one_mul_rpow_le (3 * A) hβ hη
  refine ⟨p + 2 * s, 12 * A / κ ^ 2, by linarith, by positivity, ?_⟩
  intro d hd hd₁
  let h : ℝ := κ * d ^ s
  have hh : 0 < h := mul_pos hκ (Real.rpow_pos_of_pos hd _)
  have hhd : h ≤ d := by
    have hds : d ^ s ≤ d := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd₁ hs
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hd.le _) hκ₁).trans hds
  refine ⟨h, hh, hhd, ?_⟩
  intro M N hM hN
  have hsβ : s * β = p + β := by
    dsimp [s]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hβ.ne', add_comm]
  have hsmall : d ^ (-p) * h ^ β ≤ κ ^ β := by
    calc
      d ^ (-p) * h ^ β = κ ^ β * d ^ β := by
        dsimp only [h]
        rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le, hsβ,
          mul_left_comm, ← Real.rpow_add hd]
        rw [show -p + (p + β) = β by ring]
      _ ≤ κ ^ β := mul_le_of_le_one_right (Real.rpow_nonneg hκ.le _)
        (Real.rpow_le_one hd.le hd₁ hβ.le)
  have hlow : A * d ^ (-p) * (12 * M / h ^ 2) =
      (12 * A / κ ^ 2) * d ^ (-(p + 2 * s)) * M := by
    have hh2 : h ^ 2 = κ ^ 2 * d ^ (2 * s) := by
      simp only [h, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      simp only [Nat.cast_ofNat, mul_comm s 2]
    have hpow : d ^ (-(p + 2 * s)) = d ^ (-p) / d ^ (2 * s) := by
      rw [← Real.rpow_sub hd]
      congr 1
      ring
    rw [hh2, hpow, div_mul_div_comm, div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    ring
  have htop : A * d ^ (-p) * (3 * h ^ β * N) ≤ η * N := by
    calc
      _ = 3 * A * (d ^ (-p) * h ^ β) * N := by ring
      _ ≤ (3 * A * κ ^ β) * N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by positivity)) hN
      _ ≤ _ := mul_le_mul_of_nonneg_right hκβ hN
  change A * d ^ (-p) * (12 * M / h ^ 2 + 3 * h ^ β * N) ≤ _
  rw [mul_add, hlow, add_comm (12 * A / κ ^ 2 * d ^ (-(p + 2 * s)) * M)]
  exact add_le_add htop le_rfl

end Schauder
