import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NormalizedAngularSobolevRealization
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields

/-! # Sobolev realization of the weighted base directions

Angular chart estimates for a field and its two-point differences on the
normalized base ball control the completed angular Sobolev norms of its
weighted base derivatives.
-/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

local notation "𝔹(" n ")" => ball ((1, 0) : Point n) (1 / 8)

private theorem smoothNormalSection_eq_of_ambient_eq {u v : SmoothNormalSection A}
    (h : ∀ θ, (u.val θ).val = (v.val θ).val) : u = v :=
  Subtype.ext (funext fun θ => Subtype.ext (h θ))

private theorem smoothLinkSobolev_eq_zero_of_ambient_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ) (u : SmoothNormalSection A)
    (hu : ∀ θ, (u.val θ).val = 0) : smoothLinkSobolev A hsphere m u = 0 := by
  simpa only [zero_smul, add_zero] using
    smoothLinkSobolev_linear_combination A hsphere m u u u 0 0 (fun θ => by
      apply Subtype.ext
      simpa only [zero_smul, add_zero, Submodule.coe_zero] using hu θ)

private theorem dist_le_jointDist (e e' : Point n) : dist e e' ≤ jointDist e e' := by
  rw [jointDist, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Uniform angular jet estimates on the chart cores give actual `H^(s + 2 - j)`
supremum and joint Hölder bounds for all weighted directional fields through
base order two. Each direction tuple has one exact section on the ball, used
for every two-point comparison and every exponent in `[0, 1]`. -/
theorem AnnularChartCover.exists_weighted_directional_sobolev_bounds
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℕ → ℕ → ℝ) (hK : ∀ j m, 0 ≤ K j m) (s : ℕ) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
    ∀ (V : (j : ℕ) → Point n → (Fin j → Point n) → Γ → Vec d) {a : ℝ}, 0 ≤ a →
      (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w θ, V j e w θ ∈ sphericalNormalFiber Γ θ) →
      (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w b p, p ∈ closedBall (C.center b) (C.radius b) →
        ContDiffAt ℝ ∞ (fun q => V j e w (A.param (C.index b) q)) p) →
      (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w, (∀ i, ‖w i‖ ≤ 1) →
        ∀ b p, p ∈ closedBall (C.center b) (C.radius b) → ∀ m,
          ‖iteratedFDeriv ℝ m (fun q => V j e w (A.param (C.index b) q)) p‖ ≤ K j m * a) →
      (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ e' ∈ 𝔹(n), ∀ w, (∀ i, ‖w i‖ ≤ 1) →
        ∀ b p, p ∈ closedBall (C.center b) (C.radius b) → ∀ m,
          ‖iteratedFDeriv ℝ m (fun q =>
            V j e w (A.param (C.index b) q) - V j e' w (A.param (C.index b) q)) p‖ ≤
              K j m * a * dist e e') →
      ∃ u : (j : ℕ) → Point n → (Fin j → Point n) → SmoothNormalSection A,
        (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w θ, ((u j e w).val θ).val = V j e w θ) ∧
        ∀ j ≤ 2, ∀ w, (∀ i, ‖w i‖ ≤ 1) → ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
          AnnularBaseHolderBound (fun e => smoothLinkSobolev A hsphere (s + 2 - j) (u j e w))
            α (M j * a) := by
  classical
  choose B hB hbound using fun j =>
    C.exists_smoothLinkSobolev_sub_le_of_chart_derivative_bounds hsphere (K j) (hK j)
  refine ⟨fun j => B j (s + 2 - j), fun j => hB j _, ?_⟩
  intro V a ha hnormal hsmooth hjets hsubjets
  let U₀ : SmoothNormalSection A := ⟨0, fun _ _ => contDiffOn_const⟩
  let u (j : ℕ) (e : Point n) (w : Fin j → Point n) : SmoothNormalSection A :=
    if h : j ≤ 2 ∧ e ∈ 𝔹(n) then
      (C.exists_realizedSmoothNormalSection (V j e w) (hnormal j h.1 e h.2 w)
        (hsmooth j h.1 e h.2 w)).choose
    else U₀
  have hu (j : ℕ) (hj : j ≤ 2) (e : Point n) (he : e ∈ 𝔹(n)) (w : Fin j → Point n)
      (θ : Γ) : ((u j e w).val θ).val = V j e w θ := by
    dsimp only [u]
    rw [dite_eq_left ⟨hj, he⟩]
    exact congrFun (C.exists_realizedSmoothNormalSection (V j e w)
      (hnormal j hj e he w) (hsmooth j hj e he w)).choose_spec θ
  refine ⟨u, hu, ?_⟩
  intro j hj w hw α hα hα₁
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨u₀, u₁, hu₀, hu₁, hest⟩ := hbound j (fun _ => 0) (V j e w) a ha
      (fun θ => ⟨Submodule.zero_mem _, hnormal j hj e he w θ⟩)
      (fun b p hp => ⟨contDiffAt_const, hsmooth j hj e he w b p hp⟩)
      (fun b p hp m => by simpa only [sub_zero] using hjets j hj e he w hw b p hp m)
    have hu₁e : u₁ = u j e w := smoothNormalSection_eq_of_ambient_eq fun θ =>
      (congrFun hu₁ θ).trans (hu j hj e he w θ).symm
    have hu₀zero := smoothLinkSobolev_eq_zero_of_ambient_zero hsphere (s + 2 - j) u₀
      (fun θ => congrFun hu₀ θ)
    simpa only [hu₁e, hu₀zero, sub_zero] using hest (s + 2 - j)
  · intro e he e' he'
    obtain ⟨u₀, u₁, hu₀, hu₁, hest⟩ := hbound j (V j e' w) (V j e w)
      (a * dist e e') (mul_nonneg ha dist_nonneg)
      (fun θ => ⟨hnormal j hj e' he' w θ, hnormal j hj e he w θ⟩)
      (fun b p hp => ⟨hsmooth j hj e' he' w b p hp, hsmooth j hj e he w b p hp⟩)
      (fun b p hp m => by
        simpa only [mul_assoc] using hsubjets j hj e he e' he' w hw b p hp m)
    have hu₀e' : u₀ = u j e' w := smoothNormalSection_eq_of_ambient_eq fun θ =>
      (congrFun hu₀ θ).trans (hu j hj e' he' w θ).symm
    have hu₁e : u₁ = u j e w := smoothNormalSection_eq_of_ambient_eq fun θ =>
      (congrFun hu₁ θ).trans (hu j hj e he w θ).symm
    have hd : dist e e' ≤ 1 :=
      (dist_triangle_right e e' ((1, 0) : Point n)).trans
        ((add_le_add (mem_ball.mp he).le (mem_ball.mp he').le).trans (by norm_num))
    have hexp : dist e e' ≤ jointDist e e' ^ α := calc
      dist e e' = dist e e' ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ dist e e' ^ α := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd hα hα₁
      _ ≤ jointDist e e' ^ α := Real.rpow_le_rpow dist_nonneg (dist_le_jointDist e e') hα
    exact (by simpa only [hu₀e', hu₁e, mul_assoc] using hest (s + 2 - j) :
      ‖smoothLinkSobolev A hsphere (s + 2 - j) (u j e w) -
        smoothLinkSobolev A hsphere (s + 2 - j) (u j e' w)‖ ≤
          B j (s + 2 - j) * a * dist e e').trans
            (mul_le_mul_of_nonneg_left hexp (mul_nonneg (hB j _) ha))

private theorem multilinear_bound_of_unit_tuples {j : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : (∀ _ : Fin j, Point n) →ₘₗ[ℝ] E) {M : ℝ}
    (hbound : ∀ w, (∀ i, ‖w i‖ ≤ 1) → ‖F w‖ ≤ M) (w : Fin j → Point n) :
    ‖F w‖ ≤ M * ∏ i, ‖w i‖ := by
  by_cases hw : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hw
    rw [F.map_coord_zero i hi, norm_zero,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero]), mul_zero]
  · have hwpos (i : Fin j) : 0 < ‖w i‖ := norm_pos_iff.mpr fun hi => hw ⟨i, hi⟩
    let u (i : Fin j) := ‖w i‖⁻¹ • w i
    have hu (i : Fin j) : ‖u i‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwpos i).le),
        inv_mul_cancel₀ (hwpos i).ne']
    have hw_eq : w = fun i => ‖w i‖ • u i := by
      funext i
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (hwpos i).ne', one_smul]
    have hFu : F w = (∏ i, ‖w i‖) • F u :=
      (congrArg F hw_eq).trans (F.map_smul_univ (fun i => ‖w i‖) u)
    rw [hFu, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound u fun i => (hu i).le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Exact directionwise Sobolev realizations of a pointwise multilinear field
assemble into continuous Sobolev-valued tensors. Their operator norm and joint
Hölder bounds use the same constants as the bounds on unit tuples. -/
theorem exists_weighted_sobolev_multilinear_realization
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    {V : (j : ℕ) → Point n → Γ → ContinuousMultilinearMap ℝ (fun _ : Fin j => Point n) (Vec d)}
    (u : (j : ℕ) → Point n → (Fin j → Point n) → SmoothNormalSection A)
    (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hu : ∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w θ, ((u j e w).val θ).val = V j e θ w)
    (hbound : ∀ j ≤ 2, ∀ w, (∀ i, ‖w i‖ ≤ 1) → ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
      AnnularBaseHolderBound (fun e => smoothLinkSobolev A hsphere (s + 2 - j) (u j e w)) α (M j)) :
    ∃ T : (j : ℕ) → Point n →
        ContinuousMultilinearMap ℝ (fun _ : Fin j => Point n) (LinkSobolev A (s + 2 - j)),
      (∀ j ≤ 2, ∀ e ∈ 𝔹(n), ∀ w,
        T j e w = smoothLinkSobolev A hsphere (s + 2 - j) (u j e w)) ∧
      ∀ j ≤ 2, ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → AnnularBaseHolderBound (T j) α (M j) := by
  classical
  let F (j : ℕ) (hj : j ≤ 2) (e : Point n) (he : e ∈ 𝔹(n)) :
      (∀ _ : Fin j, Point n) →ₘₗ[ℝ] LinkSobolev A (s + 2 - j) :=
    { toFun := fun w => smoothLinkSobolev A hsphere (s + 2 - j) (u j e w)
      map_update_add' := fun w i x y => by
        simpa only [one_smul] using
          smoothLinkSobolev_linear_combination A hsphere (s + 2 - j)
            (u j e (Function.update w i x)) (u j e (Function.update w i y))
            (u j e (Function.update w i (x + y))) 1 1 (fun θ => by
              apply Subtype.ext
              simpa only [one_smul, Submodule.coe_add, hu j hj e he] using
                (V j e θ).map_update_add w i x y)
      map_update_smul' := fun w i c x => by
        simpa only [RingHom.id_apply, zero_smul, add_zero] using
          smoothLinkSobolev_linear_combination A hsphere (s + 2 - j)
            (u j e (Function.update w i x)) (u j e (Function.update w i x))
            (u j e (Function.update w i (c • x))) c 0 (fun θ => by
              apply Subtype.ext
              simpa only [zero_smul, add_zero, Submodule.coe_smul, hu j hj e he] using
                (V j e θ).map_update_smul w i c x) }
  let T (j : ℕ) (e : Point n) :
      ContinuousMultilinearMap ℝ (fun _ : Fin j => Point n) (LinkSobolev A (s + 2 - j)) :=
    if h : j ≤ 2 ∧ e ∈ 𝔹(n) then
      let L := F j h.1 e h.2
      L.mkContinuous (M j) (multilinear_bound_of_unit_tuples L fun w hw =>
        (hbound j h.1 w hw le_rfl zero_le_one).1 e h.2)
    else 0
  have hTeval (j : ℕ) (hj : j ≤ 2) (e : Point n) (he : e ∈ 𝔹(n)) (w : Fin j → Point n) :
      T j e w = smoothLinkSobolev A hsphere (s + 2 - j) (u j e w) := by
    dsimp only [T]
    rw [dite_eq_left ⟨hj, he⟩]
    rfl
  refine ⟨T, hTeval, ?_⟩
  intro j hj α hα hα₁
  refine ⟨?_, ?_⟩
  · intro e he
    refine ContinuousMultilinearMap.opNorm_le_bound (hM j)
      (multilinear_bound_of_unit_tuples (T j e).toMultilinearMap fun w hw => ?_)
    change ‖T j e w‖ ≤ M j
    rw [hTeval j hj e he]
    exact (hbound j hj w hw hα hα₁).1 e he
  · intro e he e' he'
    have hdist : 0 ≤ jointDist e e' := add_nonneg (abs_nonneg _) (norm_nonneg _)
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (hM j) (Real.rpow_nonneg hdist _))
      (multilinear_bound_of_unit_tuples (T j e - T j e').toMultilinearMap fun w hw => ?_)
    change ‖T j e w - T j e' w‖ ≤ M j * jointDist e e' ^ α
    rw [hTeval j hj e he, hTeval j hj e' he']
    exact (hbound j hj w hw hα hα₁).2 e he e' he'

end Schauder.Analyticity
