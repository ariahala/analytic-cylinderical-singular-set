import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessAxialInverse
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessChartCores
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalIntersection

/-! # Passing from the rotated annular parametrization to horizontal coordinates -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The full physical error pulled back to a link chart. -/
def witnessErrorChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (E : ℝ × Γ × Vec n → Vec d × Vec n) (p : ℝ × Vec l × Vec n) : Vec d × Vec n :=
  E (p.1, A.param i p.2.1, p.2.2)

/-- The full physical error and its derivative on the aligned angular cores. -/
def WitnessErrorSmall (C : AnnularChartCover A)
    (E : ℝ × Γ × Vec n → Vec d × Vec n) (s : ℝ) : Prop :=
  ∀ i : Fin C.count, ∀ p : ℝ × Vec l × Vec n, p.1 ∈ Ioo (1/3) 3 →
    p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ < 3 →
    let e := witnessErrorChart A (C.index i) E
    ContDiffAt ℝ ∞ e p ∧ ‖e p‖ ≤ s ∧ ‖fderiv ℝ e p‖ ≤ s

variable {C : AnnularChartCover A} {E : ℝ × Γ × Vec n → Vec d × Vec n} {s : ℝ}

theorem WitnessErrorSmall.axial (hE : WitnessErrorSmall C E s) (hs : s ≤ 1/2) :
    WitnessAxialSmall C (fun p => (E p).2) := by
  let : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  intro i p ht hq hz
  let e := witnessErrorChart A (C.index i) E
  obtain ⟨h, hv, hd⟩ := hE i p ht hq hz
  refine ⟨h.snd, (norm_snd_le (e p)).trans (hv.trans hs), ?_⟩
  change ‖fderiv ℝ (fun x => (e x).2) p‖ ≤ 1 / 2
  rw [((h.differentiableAt (by simp)).hasFDerivAt.snd).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  exact ((norm_snd_le ((fderiv ℝ e p) w)).trans ((fderiv ℝ e p).le_opNorm w)).trans
    (mul_le_mul_of_nonneg_right (hd.trans hs) (norm_nonneg w))

variable (E) in
/-- The transverse error evaluated at the unique aligned axial parameter over the physical point. -/
def witnessHorizontalHeight (p : ℝ × Γ × Vec n) : Vec d :=
  (E (p.1, p.2.1, witnessAxialInverse (fun q => (E q).2) p)).1

/-- Changing the axial coordinate costs at most a factor of two in the chartwise first-order bound. -/
theorem witnessHorizontalHeight_chartSmall (hE : WitnessErrorSmall C E s)
    (hs0 : 0 ≤ s) (hs : s ≤ 1/2) (i : Fin C.count) :
    UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (witnessHorizontalHeight E) (2 * s) := by
  let : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  let Z := witnessAxialChart A (C.index i) (witnessAxialInverse (fun q => (E q).2))
  let F := fun x : ℝ × Vec l × Vec n => (x.1, x.2.1, Z x)
  let e := witnessErrorChart A (C.index i) E
  let v := unitAnnulusHorizontalChartField A (C.index i) (witnessHorizontalHeight E)
  have hb (p : ℝ × Vec l × Vec n) (hp : p ∈ witnessHorizontalDomain C i) :
      ContDiffAt ℝ ∞ v p ∧ ‖v p‖ ≤ 2 * s ∧ ‖fderiv ℝ v p‖ ≤ 2 * s := by
    have hq := ball_subset_closedBall hp.2.1
    have hy : ‖p.2.2‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hp.2.2
    obtain ⟨hF, hFn⟩ := witnessAxialInverse_substitution (hE.axial hs) i p hp.1 hq hy
    have hz := (witnessAxialInverse_spec (hE.axial hs) hp.1 (A.param (C.index i) p.2.1) hy).1
    obtain ⟨he, hv, hd⟩ := hE i (F p) hp.1 hq hz
    have hcomp : HasFDerivAt v _ p :=
      ((he.differentiableAt (by simp)).hasFDerivAt.comp p
        (hF.differentiableAt (by simp)).hasFDerivAt).fst
    refine ⟨(he.comp p hF).fst, (norm_fst_le (e (F p))).trans (by linarith only [hv, hs0]), ?_⟩
    rw [hcomp.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hn := (fderiv ℝ F p).le_opNorm w
    have ha := (fderiv ℝ e (F p)).le_opNorm ((fderiv ℝ F p) w)
    calc
      _ ≤ ‖(fderiv ℝ e (F p)) ((fderiv ℝ F p) w)‖ := norm_fst_le _
      _ ≤ s * ‖(fderiv ℝ F p) w‖ :=
        ha.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      _ ≤ s * (2 * ‖w‖) := mul_le_mul_of_nonneg_left
        (hn.trans (mul_le_mul_of_nonneg_right hFn (norm_nonneg _))) hs0
      _ = _ := by ring
  exact ⟨fun p hp => (hb p hp).1.contDiffWithinAt, fun p hp => (hb p hp).2.1,
    fun p hp => (hb p hp).2.2⟩

/-- Parameters in the open radial interval with axial norm below the prescribed radius. -/
def witnessParameterRegion (Γ : Set (Vec d)) (n : ℕ) (a : ℝ) : Set (ℝ × Γ × Vec n) :=
  {p | p.1 ∈ Ioo (1/3) 3 ∧ ‖p.2.2‖ < a}

variable (E) in
/-- Physical graph in the aligned axial parameter. -/
def witnessPhysicalGraph (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (p.1 • p.2.1.val, p.2.2) + E p

variable (E) in
/-- The same graph parametrized by the physical axial coordinate. -/
def witnessHorizontalGraph (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (p.1 • p.2.1.val + witnessHorizontalHeight E p, p.2.2)

variable (hax : WitnessAxialSmall C (fun p => (E p).2))
include hax

theorem witnessHorizontalGraph_eq_physical {p : ℝ × Γ × Vec n} (hp : p ∈ witnessParameterRegion Γ n 2) :
    witnessHorizontalGraph E p =
      witnessPhysicalGraph E (p.1, p.2.1, witnessAxialInverse (fun q => (E q).2) p) := by
  exact Prod.ext rfl (witnessAxialInverse_spec hax hp.1 p.2.1 hp.2).2.symm

theorem witnessPhysicalGraph_eq_horizontal {p : ℝ × Γ × Vec n} (hp : p ∈ witnessParameterRegion Γ n 3) :
    witnessPhysicalGraph E p = witnessHorizontalGraph E (p.1, p.2.1, (witnessPhysicalGraph E p).2) := by
  rcases p with ⟨t, θ, z⟩
  refine Prod.ext ?_ rfl
  change t • θ.val + (E (t, θ, z)).1 =
    t • θ.val + (E (t, θ, witnessAxialInverse (fun q => (E q).2) (t, θ, z + (E (t, θ, z)).2))).1
  rw [witnessAxialInverse_apply_forward hax hp.1 θ hp.2]

theorem witnessHorizontalGraph_image :
    witnessHorizontalGraph E '' witnessParameterRegion Γ n 2 =
      (witnessPhysicalGraph E '' witnessParameterRegion Γ n 3) ∩ {q | ‖q.2‖ < 2} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.1, p.2.1, witnessAxialInverse (fun q => (E q).2) p),
      ⟨hp.1, (witnessAxialInverse_spec hax hp.1 p.2.1 hp.2).1⟩,
      (witnessHorizontalGraph_eq_physical hax hp).symm⟩, hp.2⟩
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨(p.1, p.2.1, (witnessPhysicalGraph E p).2), ⟨hp.1, hq⟩, (witnessPhysicalGraph_eq_horizontal hax hp).symm⟩

theorem witnessHorizontalGraph_injOn (hinj : InjOn (witnessPhysicalGraph E) (witnessParameterRegion Γ n 3)) :
    InjOn (witnessHorizontalGraph E) (witnessParameterRegion Γ n 2) := by
  intro p hp q hq he
  have hy := congrArg Prod.snd he
  rw [witnessHorizontalGraph_eq_physical hax hp, witnessHorizontalGraph_eq_physical hax hq] at he
  have hz := hinj (x₁ := (p.1, p.2.1, witnessAxialInverse (fun x => (E x).2) p))
    (x₂ := (q.1, q.2.1, witnessAxialInverse (fun x => (E x).2) q))
    ⟨hp.1, (witnessAxialInverse_spec hax hp.1 p.2.1 hp.2).1⟩
    ⟨hq.1, (witnessAxialInverse_spec hax hq.1 q.2.1 hq.2).1⟩ he
  have ht := congrArg Prod.fst hz
  have hθ := congrArg (fun x => x.2.1) hz
  exact Prod.ext ht (Prod.ext hθ hy)

end

end Schauder.Analyticity
