import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionPathIFT

/-! # The moving chart intersection along an affine interpolation

The chart domains, the allowed size of the endpoint perturbations, and the inverse
bound are fixed at the model. On the selected product domain the same branch is smooth
in the interpolation parameter, the translation and link parameters, and all base variables.
-/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem norm_affine_interpolation_le
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : Y}
    {ε t : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ‖(1 - t) • a + t • b‖ ≤ 4 * ε := by
  have ht₁ : |1 - t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht₂ : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  calc
    _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = |1 - t| * ‖a‖ + |t| * ‖b‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * ε + 2 * ε := add_le_add
      (mul_le_mul ht₁ ha (norm_nonneg _) (by norm_num))
      (mul_le_mul ht₂ hb (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The chart residual of the interpolated horizontal parametrization at time `t`.
The model cone is common to both endpoints, so only the chart perturbations are interpolated. -/
noncomputable def unitAnnulusMovingIntersectionResidual
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (u₀ u₁ : ℝ × Vec l × Vec n → Vec d) (t : ℝ) :=
  unitAnnulusIntersectionResidual A i p₀ Θ T (fun w => (1 - t) • u₀ w + t • u₁ w)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The open chart branch of the interpolated intersection, its unknown derivative and
its time derivative. Invertibility and its norm bound hold throughout the larger
closed product ball. The same graph gives the roots and both derivative statements. -/
structure UnitAnnulusMovingIntersectionPath
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (u₀ u₁ : ℝ × Vec l × Vec n → Vec d)
    (e₀ : UnitAnnulusSliceParameters B l d n) (z₀ : UnitAnnulusSliceUnknowns A i p₀)
    (s R ρ C : ℝ) where
  graph : ℝ × UnitAnnulusSliceParameters B l d n → UnitAnnulusSliceUnknowns A i p₀
  smooth : ContDiffOn ℝ ∞ graph (Ioo (-1 : ℝ) 2 ×ˢ ball e₀ s)
  root : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ ball e₀ s,
    graph (t, e) ∈ ball z₀ R ∧
      unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t (e, graph (t, e)) = 0 ∧
      ∀ z ∈ ball z₀ R,
        unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t (e, z) = 0 → z = graph (t, e)
  inverse_bound : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ closedBall e₀ ρ, ∀ z ∈ closedBall z₀ ρ,
    let D := fderiv ℝ (fun v => unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t (e, v)) z
    D.IsInvertible ∧ ‖D.inverse‖ ≤ C
  velocity : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ ball e₀ s,
    let z := graph (t, e)
    let w := (z.1, z.2.1, e.2.2.2)
    let D := fderiv ℝ (fun v => unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t (e, v)) z
    HasDerivAt (fun σ => graph (σ, e)) (-(D.inverse (u₁ w - u₀ w))) t ∧
      ‖deriv (fun σ => graph (σ, e)) t‖ ≤ C * ‖u₁ w - u₀ w‖

variable [CompleteSpace B]

set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The chart moving-intersection identity in Lemma 2.7. The model neighborhood, both
inner balls, and the larger closed box on which the inverse is controlled are
independent of the two endpoint perturbations. -/
theorem exists_unitAnnulusMovingIntersectionPath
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
    let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
    ∃ (W : Set (E × X)) (s R ρ ε C : ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ F₀ W ∧
      0 < s ∧ 0 < R ∧ 0 < ρ ∧ 0 < ε ∧ 0 < C ∧ closedBall e₀ ρ ×ˢ closedBall z₀ ρ ⊆ W ∧
      ball e₀ s ⊆ closedBall e₀ (ρ / 2) ∧ ball z₀ R ⊆ closedBall z₀ (ρ / 2) ∧
      (∀ w ∈ W, w.2 ∈ ball z₀ Rmax ∧ 0 < w.2.1 ∧ w.2.2.1 ∈ (A.param i).source ∧
        (w.2.1, w.2.2.1, w.1.2.2.2) ∈ G) ∧
      ∀ u₀ u₁ : ℝ × Vec l × Vec n → Vec d,
        ContDiffOn ℝ ∞ u₀ G → ContDiffOn ℝ ∞ u₁ G →
        (∀ w ∈ G, ‖u₀ w‖ ≤ ε ∧ ‖fderiv ℝ u₀ w‖ ≤ ε) →
        (∀ w ∈ G, ‖u₁ w‖ ≤ ε ∧ ‖fderiv ℝ u₁ w‖ ≤ ε) →
        Nonempty (UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ C) := by
  let E := UnitAnnulusSliceParameters B l d n
  let N := ↥(sphericalNormalFiber Γ (A.param i p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let Z := ℝ × Vec l × Vec n
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let _ : NormedAddCommGroup N := Submodule.normedAddCommGroup (sphericalNormalFiber Γ (A.param i p₀))
  let _ : NormedSpace ℝ N := Submodule.normedSpace (sphericalNormalFiber Γ (A.param i p₀))
  let _ : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  let _ : NormedAddCommGroup X := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ X := Prod.normedSpace
  let _ : NormedAddCommGroup E := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ E := Prod.normedSpace
  let lift : E × X →L[ℝ] Z := unitAnnulusHorizontalArgsL A i p₀
  let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : Z → Vec d)
  obtain ⟨V, W, L, _, _, hW, hcenter, hdom, _, hF₀, hzero, hModel⟩ :=
    exists_unitAnnulusIntersectionModelNeighborhood A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T
      hU h0 hΘ hT hΘ₀ hT₀ hG hG₀ Rmax hRmax
  obtain ⟨ρ, δ, C, hρ, hδ, hC, hClosed, hInv⟩ :=
    exists_uniform_inverse_of_pulledBack_perturbation F₀ L lift e₀ z₀ hW hcenter hF₀ hModel
  let P := ball e₀ (ρ / 2) ×ˢ ball z₀ (ρ / 2)
  have hPW : P ⊆ W := fun w hw => hClosed
    ⟨mem_closedBall.mpr ((mem_ball.mp hw.1).le.trans (half_le_self hρ.le)),
     mem_closedBall.mpr ((mem_ball.mp hw.2).le.trans (half_le_self hρ.le))⟩
  have hlift (w : E × X) (hw : w ∈ W) : lift w ∈ G := (hdom w hw).2.2.2.2.2
  obtain ⟨s, R, η, hs, hR, hη, hSmall, hSolve⟩ :=
    exists_contDiff_implicitGraph_of_small_pulledBack_perturbation F₀ L lift e₀ z₀
      (isOpen_ball.prod isOpen_ball) ⟨mem_ball_self (half_pos hρ), mem_ball_self (half_pos hρ)⟩
      (hF₀.mono hPW) hzero hModel hG (fun w hw => hlift w (hPW hw))
  let ε := min η δ / 4
  have hε : 0 < ε := div_pos (lt_min hη hδ) (by norm_num)
  have hεη : 4 * ε ≤ η := by dsimp [ε]; linarith only [min_le_left η δ]
  have hεδ : 4 * ε ≤ δ := by dsimp [ε]; linarith only [min_le_right η δ]
  have heHalf (e : E) (he : e ∈ ball e₀ s) : e ∈ closedBall e₀ (ρ / 2) :=
    ball_subset_closedBall ((hSmall (show (e, z₀) ∈ ball e₀ s ×ˢ ball z₀ R from
      ⟨he, mem_ball_self hR⟩)).1)
  have hzHalf (z : X) (hz : z ∈ ball z₀ R) : z ∈ closedBall z₀ (ρ / 2) :=
    ball_subset_closedBall ((hSmall (show (e₀, z) ∈ ball e₀ s ×ˢ ball z₀ R from
      ⟨mem_ball_self hs, hz⟩)).2)
  refine ⟨W, s, R, ρ, ε, C, hW, hF₀, hs, hR, hρ, hε, hC, hClosed,
    fun e he => heHalf e he, fun z hz => hzHalf z hz, fun w hw =>
      ⟨(hdom w hw).1, (hdom w hw).2.2.2⟩, ?_⟩
  intro u₀ u₁ hu₀ hu₁ hb₀ hb₁
  let I := Ioo (-1 : ℝ) 2
  let S := I ×ˢ ball e₀ s
  let u (t : ℝ) (w : Z) := (1 - t) • u₀ w + t • u₁ w
  let F (t : ℝ) (w : E × X) := unitAnnulusMovingIntersectionResidual A i p₀ Θ T u₀ u₁ t w
  have hF (t : ℝ) (w : E × X) : F t w = F₀ w + u t (lift w) :=
    unitAnnulusIntersectionResidual_eq_model_add A i p₀ Θ T _ w
  have hu (t : ℝ) : ContDiffOn ℝ ∞ (u t) G :=
    (hu₀.const_smul (1 - t)).add (hu₁.const_smul t)
  have hbound (t : ℝ) (ht : t ∈ I) (w : Z) (hw : w ∈ G) :
      ‖u t w‖ ≤ 4 * ε ∧ ‖fderiv ℝ (u t) w‖ ≤ 4 * ε := by
    have h₀ := ((hu₀ w hw).contDiffAt (hG.mem_nhds hw)).differentiableAt (by simp)
    have h₁ := ((hu₁ w hw).contDiffAt (hG.mem_nhds hw)).differentiableAt (by simp)
    refine ⟨norm_affine_interpolation_le (hb₀ w hw).1 (hb₁ w hw).1 ht, ?_⟩
    rw [show fderiv ℝ (u t) w = (1 - t) • fderiv ℝ u₀ w + t • fderiv ℝ u₁ w from
      ((h₀.hasFDerivAt.const_smul (1 - t)).add (h₁.hasFDerivAt.const_smul t)).fderiv]
    exact norm_affine_interpolation_le (hb₀ w hw).2 (hb₁ w hw).2 ht
  have hRoots (p : ℝ × E) (hp : p ∈ S) :
      ∃ z ∈ ball z₀ R, F p.1 (p.2, z) = 0 ∧
        ∀ v ∈ ball z₀ R, F p.1 (p.2, v) = 0 → v = z := by
    obtain ⟨g, _, hg⟩ := hSolve (u p.1) (hu p.1)
      (fun w hw => (hbound p.1 hp.1 w hw).1.trans hεη)
      (fun w hw => (hbound p.1 hp.1 w hw).2.trans hεη)
    refine ⟨g p.2, ?_⟩
    simpa only [hF] using hg p.2 hp.2
  classical
  let g (p : ℝ × E) : X := if hp : p ∈ S then (hRoots p hp).choose else z₀
  have hgraph (p : ℝ × E) (hp : p ∈ S) : g p ∈ ball z₀ R ∧ F p.1 (p.2, g p) = 0 ∧
      ∀ v ∈ ball z₀ R, F p.1 (p.2, v) = 0 → v = g p := by
    simpa only [g, dite_eq_left hp] using (hRoots p hp).choose_spec
  have hinv (t : ℝ) (ht : t ∈ I) (e : E) (he : e ∈ closedBall e₀ ρ)
      (z : X) (hz : z ∈ closedBall z₀ ρ) :
      let D := fderiv ℝ (fun v => F t (e, v)) z
      D.IsInvertible ∧ ‖D.inverse‖ ≤ C := by
    have hw := hlift (e, z) (hClosed ⟨he, hz⟩)
    simp only [hF]
    exact hInv (e, z) ⟨he, hz⟩ (u t)
      (((hu t _ hw).contDiffAt (hG.mem_nhds hw)).differentiableAt (by simp))
      ((hbound t ht _ hw).2.trans hεδ)
  let H (w : (ℝ × E) × X) := F w.1.1 (w.1.2, w.2)
  have hSmooth (w : (ℝ × E) × X) (hw : w ∈ S ×ˢ ball z₀ R) : ContDiffAt ℝ ∞ H w := by
    have hwW := hPW (hSmall (show (w.1.2, w.2) ∈ ball e₀ s ×ˢ ball z₀ R from ⟨hw.1.2, hw.2⟩))
    have hwG := hlift _ hwW
    have hPair : ContDiffAt ℝ ∞ (fun v : (ℝ × E) × X => (v.1.2, v.2)) w :=
      contDiffAt_fst.snd.prodMk contDiffAt_snd
    have ht : ContDiffAt ℝ ∞ (fun v : (ℝ × E) × X => v.1.1) w := contDiffAt_fst.fst
    have hArgs := lift.contDiff.contDiffAt.comp w hPair
    have h₀ := ((hu₀ _ hwG).contDiffAt (hG.mem_nhds hwG)).comp w hArgs
    have h₁ := ((hu₁ _ hwG).contDiffAt (hG.mem_nhds hwG)).comp w hArgs
    simp only [H, hF, u]
    exact (((hF₀ _ hwW).contDiffAt (hW.mem_nhds hwW)).comp w hPair).add
      (((contDiffAt_const.sub ht).smul h₀).add (ht.smul h₁))
  have hLocalInv (p : ℝ × E) (hp : p ∈ S) :=
    hinv p.1 hp.1 p.2 (closedBall_subset_closedBall (half_le_self hρ.le) (heHalf _ hp.2))
      (g p) (closedBall_subset_closedBall (half_le_self hρ.le) (hzHalf _ (hgraph p hp).1))
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hg : ContDiffOn ℝ ∞ g S :=
    contDiffOn_implicitGraph_of_unique_roots (F := H) hS isOpen_ball
      (fun w hw => (hSmooth w hw).contDiffWithinAt) hgraph (fun p hp => (hLocalInv p hp).1)
  refine ⟨⟨g, hg, fun t ht e he => hgraph (t, e) ⟨ht, he⟩, hinv, ?_⟩⟩
  intro t ht e he
  let p := (t, e)
  let z := g p
  let w := lift (e, z)
  let D := fderiv ℝ (fun v => F t (e, v)) z
  have hp : p ∈ S := ⟨ht, he⟩
  have hAt := hSmooth (p, z) ⟨hp, (hgraph p hp).1⟩
  have hIncl : ContDiffAt ℝ ∞ (fun v : ℝ × X => ((v.1, e), v.2)) (t, z) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have hAt' : DifferentiableAt ℝ (fun v : ℝ × X => F v.1 (e, v.2)) (t, z) :=
    (ContDiffAt.comp (g := H) (t, z) hAt hIncl).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (fun σ => g (σ, e)) t :=
    (((hg _ hp).contDiffAt (hS.mem_nhds hp)).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hBranch : ∀ᶠ σ in 𝓝 t, F σ (e, g (σ, e)) = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with σ hσ
    exact (hgraph (σ, e) ⟨hσ, he⟩).2.1
  have hTime : HasDerivAt (fun σ => F σ (e, z)) (u₁ w - u₀ w) t := by
    simp only [hF, u]
    have h : HasDerivAt (fun σ => F₀ (e, z) + ((1 - σ) • u₀ w + σ • u₁ w))
        (0 + ((-1 : ℝ) • u₀ w + (1 : ℝ) • u₁ w)) t :=
      (hasDerivAt_const t (F₀ (e, z))).add
        ((((hasDerivAt_id' t).const_sub 1).smul_const (u₀ w)).add ((hasDerivAt_id' t).smul_const (u₁ w)))
    rw [zero_add, neg_one_smul, one_smul, neg_add_eq_sub] at h
    exact h
  have hVelocity : HasDerivAt (fun σ => g (σ, e)) (-(D.inverse (u₁ w - u₀ w))) t :=
    hasDerivAt_implicitGraph_of_eq_zero (F := fun v : ℝ × X => F v.1 (e, v.2))
      hAt' hg' hBranch hTime (hLocalInv p hp).1
  refine ⟨hVelocity, ?_⟩
  rw [hVelocity.deriv, norm_neg]
  exact (D.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLocalInv p hp).2 (norm_nonneg _))

end Schauder.Analyticity
