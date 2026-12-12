import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorBallEstimate
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorInterpolation
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorIteration

/-! The variable-coefficient interior estimate on finite angular truncations. -/

namespace Schauder

open Set Metric
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem div_cube_eq_rpow {x c : ℝ} (hx : 0 < x) :
    c / x ^ 3 = c * x ^ (-3 : ℝ) := by
  rw [Real.rpow_neg hx.le, Real.rpow_ofNat, div_eq_mul_inv]

/-- The uniform variable-coefficient estimate, stated for any finite family of the five
types of output in the manuscript. Both radii and all bounds on the base coefficients
precede the constant. The angular dimension and eigenvalues follow it. -/
theorem exists_uniform_superlinear_interior_estimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V)
    {aMin : ℝ≥0} (haMin : 0 < aMin) (L B : ℝ≥0) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (eigen : Fin m → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ (z : V) {u g : V → AngularModes m} {a b : V → ℝ} {M G : ℝ≥0},
        (∀ x ∈ ball z R, (aMin : ℝ) ≤ a x) → LipschitzOnWith L a (ball z R) →
        HolderBoundOn α (ball z R) b B →
        ContDiffOn ℝ 2 u (ball z R) →
        (∀ x ∈ ball z R, ‖u x‖ ≤ M) → HolderBoundOn α (ball z R) g G →
        (∀ x ∈ ball z R, Δ u x + b x • fderiv ℝ u x (e i₀) -
          a x • angularScale eigen (u x) = g x) →
        ∀ k, HolderBoundOn α (ball z r) (superlinearFrozenTerm (terms k) eigen u) (C * (M + G)) := by
  classical
  let family : κ ⊕ (ι × ι) → SuperlinearResolventTerm V
    | .inl k => terms k
    | .inr (i, j) => .second (e i) (e j)
  obtain ⟨ρ, hρ, hρ₂, C₀, hC₀, hBall⟩ :=
    exists_superlinear_interior_ball_estimate φ hα0 hα1 e i₀ family haMin L B
  let δ := min (ρ : ℝ) ((R - r) / 4)
  have hδpos : 0 < δ := lt_min (by exact_mod_cast hρ) (by linarith)
  have hδρ : δ ≤ (ρ : ℝ) := min_le_left _ _
  have hδgap : δ ≤ (R - r) / 4 := min_le_right _ _
  have hρ₂' : 2 * (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ₂
  have hδone : δ ≤ 1 := by linarith
  let A : ℝ := (Fintype.card ι : ℝ) ^ 2 * (C₀ : ℝ) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨q, C₁, hq, hC₁, hInt⟩ := exists_superlinear_interpolation_step hα1 hA
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 3)
  let p : ℝ := max q 3
  let D : ℝ := (A + C₁) * (2 : ℝ) ^ p
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨I, hI, hIterate⟩ :=
    exists_le_mul_rpow_of_le_mul_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) p
  let H := I * D * δ ^ (-p)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let s₀ : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hs₀ : 0 < s₀ := by exact_mod_cast half_pos hδpos
  have hs₀ρ : s₀ ≤ ρ := by exact_mod_cast (show δ / 2 ≤ (ρ : ℝ) by linarith)
  let J : ℝ≥0 := (12 / (δ / 2) ^ 2 + 3 * (δ / 2) ^ (1 - (α : ℝ)) * H).toNNReal
  let K : ℝ≥0 := C₀ / s₀ ^ 3 * (J + 1)
  let C : ℝ≥0 := K + 2 * K * ((δ / 4) ^ (-(α : ℝ))).toNNReal
  refine ⟨C, ?_⟩
  intro m eigen heigen z u g a b M G haMin' ha hb hu hM hG heq k
  have outerBall (x : V) (hx : x ∈ ball z r) :
      closedBall x (2 * δ) ⊆ ball z R := by
    intro y hy
    have hxy := mem_closedBall.mp hy
    have hx' := mem_ball.mp hx
    exact mem_ball.mpr ((dist_triangle y x z).trans_lt (by linarith))
  have hHess (x : V) (hx : x ∈ ball z r) :
      ∀ y ∈ ball x δ, ‖iteratedFDeriv ℝ 2 u y‖ ≤ H * ((M : ℝ) + G) := by
    have hCB := outerBall x hx
    have hsub (t : ℝ) (ht : t ≤ 2 * δ) : ball x t ⊆ ball z R :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall ht)).trans hCB
    have hcont : ContinuousOn (iteratedFDeriv ℝ 2 u) (closedBall x (2 * δ)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hu isOpen_ball (by norm_num)).mono hCB
    obtain ⟨N₀, hN₀⟩ := (isCompact_closedBall x (2 * δ)).exists_bound_of_continuousOn hcont
    let N (t : ℝ) := sSup ((fun y => ‖iteratedFDeriv ℝ 2 u y‖) '' ball x t)
    have hnbdd (t : ℝ) (ht : t ≤ 2 * δ) :
        BddAbove ((fun y => ‖iteratedFDeriv ℝ 2 u y‖) '' ball x t) := by
      refine ⟨N₀, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hN₀ y (mem_closedBall.mpr ((mem_ball.mp hy).le.trans ht))
    have hnorm (t : ℝ) (ht : t ≤ 2 * δ) (y : V) (hy : y ∈ ball x t) :
        ‖iteratedFDeriv ℝ 2 u y‖ ≤ N t := le_csSup (hnbdd t ht) ⟨y, hy, rfl⟩
    have hSup (t : ℝ) (ht : δ ≤ t) (v : ℝ)
        (hv : ∀ y ∈ ball x t, ‖iteratedFDeriv ℝ 2 u y‖ ≤ v) : N t ≤ v := by
      refine csSup_le ?_ ?_
      · exact ⟨_, x, mem_ball_self (hδpos.trans_le ht), rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hv y hy
    have hbdd : BddAbove (N '' Icc δ (2 * δ)) := by
      refine ⟨N₀, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hSup t ht.1 N₀ fun y hy => hN₀ y (mem_closedBall.mpr ((mem_ball.mp hy).le.trans ht.2))
    have hstep : ∀ t T, δ ≤ t → t < T → T ≤ 2 * δ →
        N t ≤ (1 / 2 : ℝ) * N T + (D * ((M : ℝ) + G)) * (T - t) ^ (-p) := by
      intro t T ht htT hT
      have hTpos : 0 < T := hδpos.trans (ht.trans_lt htT)
      have hN : 0 ≤ N T :=
        (norm_nonneg _).trans (hnorm T hT x (mem_ball_self hTpos))
      let d := (T - t) / 2
      have hd : 0 < d := by dsimp [d]; linarith
      have hdδ : d ≤ δ := by dsimp [d]; linarith
      have hd₁ : d ≤ 1 := hdδ.trans hδone
      obtain ⟨h, hh, hhd, hAbsorb⟩ := hInt d hd hd₁
      let d₀ : ℝ≥0 := ⟨d, hd.le⟩
      have hd₀ : 0 < d₀ := by exact_mod_cast hd
      have hdρ : d₀ ≤ ρ := by exact_mod_cast hdδ.trans hδρ
      have htd : t + d ≤ 2 * δ := by dsimp [d]; linarith
      let U := (12 * (M : ℝ) / h ^ 2 + 3 * h ^ (1 - (α : ℝ)) * N T).toNNReal
      have hUeq : (U : ℝ) = 12 * (M : ℝ) / h ^ 2 + 3 * h ^ (1 - (α : ℝ)) * N T :=
        Real.coe_toNNReal _ (by positivity)
      have hinterp := superlinear_lower_order_interpolation (u := u) (x₀ := x)
        (r := t + d) (R := T) hα1.le hh (hhd.trans hd₁) (by dsimp [d] at *; linarith)
        M.coe_nonneg hN (hu.mono (hsub T hT)) (fun y hy => hM y (hsub T hT hy)) (hnorm T hT)
      have huU : HolderBoundOn α (ball x (t + d)) u U := ⟨fun y hy => (hinterp.1 y hy).1, hinterp.2.1⟩
      have hdU : HolderBoundOn α (ball x (t + d)) (fderiv ℝ u) U := ⟨fun y hy => (hinterp.1 y hy).2, hinterp.2.2⟩
      have hpoint (y : V) (hy : y ∈ ball x t) :
          ‖iteratedFDeriv ℝ 2 u y‖ ≤ A * d ^ (-3 : ℝ) * ((U : ℝ) + G) := by
        have hsmall : ball y (d₀ : ℝ) ⊆ ball x (t + d) :=
          ball_subset_ball' (by change d + dist y x ≤ t + d; linarith [mem_ball.mp hy])
        have hyW := hsub (t + d) htd (hsmall (mem_ball_self hd))
        have hsmallW := hsmall.trans (hsub (t + d) htd)
        have hloc := hBall eigen heigen y hd₀ hdρ (haMin' y hyW) (ha.mono hsmallW)
          (hb.mono_set hsmallW) (hu.mono hsmallW) (huU.mono_set hsmall) (hdU.mono_set hsmall)
          (hG.mono_set hsmallW) (fun w hw => heq w (hsmallW hw))
        have h2 := superlinear_norm_hessian_le_of_coordinate_bounds e
          ((hu y hyW).contDiffAt (isOpen_ball.mem_nhds hyW))
          (fun i j => (hloc (.inr (i, j))).norm_le y (mem_ball_self (half_pos hd)))
        refine h2.trans ?_
        push_cast
        change (Fintype.card ι : ℝ) ^ 2 * ((↑C₀ / d ^ 3) * (↑U + ↑G)) ≤ _
        rw [div_cube_eq_rpow hd, ← mul_assoc, ← mul_assoc]
        have hA₀ : (Fintype.card ι : ℝ) ^ 2 * (C₀ : ℝ) ≤ A :=
          le_add_of_nonneg_right zero_le_one
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀ (by positivity))
          (by positivity)
      have hBase := hSup t ht _ hpoint
      have hpow (v : ℝ) (hv : v ≤ p) : d ^ (-v) ≤ d ^ (-p) :=
        Real.rpow_le_rpow_of_exponent_ge hd hd₁ (neg_le_neg hv)
      have hIneq : N t ≤ 1 / 2 * N T + (A + C₁) * (d ^ (-p) * ((M : ℝ) + G)) := by
        have hAbsU : A * d ^ (-3 : ℝ) * (U : ℝ) ≤
            1 / 2 * N T + C₁ * d ^ (-q) * (M : ℝ) := by
          rw [hUeq]
          exact hAbsorb (M : ℝ) (N T) M.coe_nonneg hN
        have hA₁ : A * d ^ (-3 : ℝ) * (G : ℝ) ≤ A * d ^ (-p) * (G : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow 3 (le_max_right _ _)) hA.le)
            G.coe_nonneg
        have hC₁' : C₁ * d ^ (-q) * (M : ℝ) ≤ C₁ * d ^ (-p) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow q (le_max_left _ _)) hC₁.le)
            M.coe_nonneg
        calc
          _ ≤ A * d ^ (-3 : ℝ) * ((U : ℝ) + G) := hBase
          _ = A * d ^ (-3 : ℝ) * (U : ℝ) + A * d ^ (-3 : ℝ) * (G : ℝ) := by ring
          _ ≤ _ := by
            have haM : 0 ≤ A * d ^ (-p) * (M : ℝ) := by positivity
            have hcG : 0 ≤ C₁ * d ^ (-p) * (G : ℝ) := by positivity
            calc
              _ ≤ (1 / 2 * N T + C₁ * d ^ (-p) * (M : ℝ)) + A * d ^ (-p) * (G : ℝ) :=
                add_le_add (hAbsU.trans (add_le_add le_rfl hC₁')) hA₁
              _ ≤ _ := by linarith only [haM, hcG, show
                (A + C₁) * (d ^ (-p) * ((M : ℝ) + G)) =
                  A * d ^ (-p) * (M : ℝ) + A * d ^ (-p) * (G : ℝ) +
                    C₁ * d ^ (-p) * (M : ℝ) + C₁ * d ^ (-p) * (G : ℝ) by ring]
      have hscale : d ^ (-p) = (2 : ℝ) ^ p * (T - t) ^ (-p) := by
        rw [show d = (T - t) / 2 from rfl, Real.div_rpow (sub_nonneg.mpr htT.le) (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) p, div_inv_eq_mul, mul_comm]
      rw [hscale] at hIneq
      exact hIneq.trans_eq (by dsimp only [D]; ring)
    have hbound := hIterate (show δ < 2 * δ by linarith) (F := D * ((M : ℝ) + G))
      (by positivity) hbdd hstep
    intro y hy
    refine (hnorm δ (by linarith) y hy).trans (hbound.trans_eq ?_)
    rw [show 2 * δ - δ = δ by ring]
    dsimp [H]
    ring
  have hlocal : ∀ x ∈ ball z r, HolderBoundOn α (ball x (δ / 4))
      (superlinearFrozenTerm (terms k) eigen u) (K * (M + G)) := by
    intro x hx
    have hsub : ball x δ ⊆ ball z R :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (outerBall x hx)
    let U := (12 * (M : ℝ) / (δ / 2) ^ 2 +
      3 * (δ / 2) ^ (1 - (α : ℝ)) * (H * ((M : ℝ) + G))).toNNReal
    have hU : U ≤ J * (M + G) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      calc
        _ ≤ 12 * ((M : ℝ) + G) / (δ / 2) ^ 2 +
            3 * (δ / 2) ^ (1 - (α : ℝ)) * (H * ((M : ℝ) + G)) := by
              gcongr
              exact le_add_of_nonneg_right G.coe_nonneg
        _ = _ := by ring
    have hinterp := superlinear_lower_order_interpolation (u := u) (x₀ := x)
      (r := δ / 2) (R := δ) (h := δ / 2) hα1.le (half_pos hδpos) (by linarith)
      (by linarith) M.coe_nonneg (by positivity : 0 ≤ H * ((M : ℝ) + G))
      (hu.mono hsub) (fun y hy => hM y (hsub hy)) (hHess x hx)
    have hsub₀ : ball x (s₀ : ℝ) ⊆ ball z R :=
      (ball_subset_ball (by change δ / 2 ≤ δ; linarith)).trans hsub
    have hloc := hBall eigen heigen x hs₀ hs₀ρ (haMin' x (hsub₀ (mem_ball_self (half_pos hδpos))))
      (ha.mono hsub₀) (hb.mono_set hsub₀) (hu.mono hsub₀)
      (show HolderBoundOn α (ball x (s₀ : ℝ)) u U from ⟨fun y hy => (hinterp.1 y hy).1, hinterp.2.1⟩)
      (show HolderBoundOn α (ball x (s₀ : ℝ)) (fderiv ℝ u) U from
        ⟨fun y hy => (hinterp.1 y hy).2, hinterp.2.2⟩)
      (hG.mono_set hsub₀) (fun y hy => heq y (hsub₀ hy)) (.inl k)
    have hradius : (s₀ : ℝ) / 2 = δ / 4 := by change (δ / 2) / 2 = δ / 4; ring
    rw [hradius] at hloc
    refine hloc.mono ?_
    calc
      _ ≤ (C₀ / s₀ ^ 3) * (J * (M + G) + (M + G)) := by
        gcongr
        exact le_add_of_nonneg_left zero_le
      _ = _ := by dsimp [K]; ring
  have hδ₄ : 0 < δ / 4 := by positivity
  have hsup (x : V) (hx : x ∈ ball z r) :
      ‖superlinearFrozenTerm (terms k) eigen u x‖ ≤ ↑(K * (M + G)) :=
    (hlocal x hx).norm_le x (mem_ball_self hδ₄)
  have hholder := holderOnWith_of_centered_balls hδ₄ hsup (fun x hx => (hlocal x hx).holder)
  have hCeq :
      K * (M + G) + 2 * (K * (M + G)) * ((δ / 4) ^ (-(α : ℝ))).toNNReal = C * (M + G) := by
    dsimp only [C]
    ring
  exact ⟨fun x hx => (hsup x hx).trans (by exact_mod_cast (show K * (M + G) ≤ C * (M + G) by
    rw [← hCeq]
    exact le_add_right le_rfl)), hCeq ▸ hholder⟩

end

end Schauder
