import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-! # Inverting the axial coordinate of an annular comparison witness -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology NNReal

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Pull back the axial correction or its inverse to a link chart. -/
def witnessAxialChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (G : ℝ × Γ × Vec n → Vec n) (p : ℝ × Vec l × Vec n) : Vec n :=
  G (p.1, A.param i p.2.1, p.2.2)

/-- Uniform smallness and pointwise smoothness of the correction on each closed angular core. -/
def WitnessAxialSmall (C : AnnularChartCover A) (G : ℝ × Γ × Vec n → Vec n) : Prop :=
  ∀ i : Fin C.count, ∀ p : ℝ × Vec l × Vec n, p.1 ∈ Ioo (1 / 3) 3 →
    p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ < 3 →
    let g := witnessAxialChart A (C.index i) G
    ContDiffAt ℝ ∞ g p ∧ ‖g p‖ ≤ 1 / 2 ∧ ‖fderiv ℝ g p‖ ≤ 1 / 2

/-- The inverse is selected in the physical fibre, independently of the choice of angular chart. -/
def witnessAxialInverse (G : ℝ × Γ × Vec n → Vec n) (p : ℝ × Γ × Vec n) : Vec n :=
  Function.invFunOn (fun z => z + G (p.1, p.2.1, z)) (ball 0 3) p.2.2

private abbrev Coords (l n : ℕ) := ℝ × Vec l × Vec n

private def axialInclusion (l n : ℕ) : Vec n →L[ℝ] Coords l n :=
  (0 : Vec n →L[ℝ] ℝ).prod ((0 : Vec n →L[ℝ] Vec l).prod (ContinuousLinearMap.id ℝ _))

private theorem axialInclusion_norm (z : Vec n) : ‖axialInclusion l n z‖ = ‖z‖ := by
  change ‖((0 : ℝ), (0 : Vec l), z)‖ = ‖z‖
  simp [Prod.norm_def]

variable {C : AnnularChartCover A} {G : ℝ × Γ × Vec n → Vec n}

private theorem axial_fibre_bounds (h : WitnessAxialSmall C G)
    {t : ℝ} (ht : t ∈ Ioo (1 / 3) 3) (θ : Γ) :
    (∀ z : Vec n, ‖z‖ < 3 → ‖G (t, θ, z)‖ ≤ 1 / 2) ∧
    ∀ z w : Vec n, ‖z‖ < 3 → ‖w‖ < 3 →
      ‖G (t, θ, z) - G (t, θ, w)‖ ≤ (1 / 2) * ‖z - w‖ := by
  obtain ⟨i, q, hq, rfl⟩ := C.covers θ
  let g := witnessAxialChart A (C.index i) G
  have hb (z : Vec n) (hz : ‖z‖ < 3) := h i (t, q, z) ht (ball_subset_closedBall hq) hz
  refine ⟨fun z hz => (hb z hz).2.1, ?_⟩
  let f := fun z : Vec n => G (t, A.param (C.index i) q, z)
  have hd (z : Vec n) (hz : ‖z‖ < 3) : HasFDerivAt f
      ((fderiv ℝ g (t,q,z)).comp (axialInclusion l n)) z := by
    have he : HasFDerivAt (fun w : Vec n => (t, q, w)) (axialInclusion l n) z :=
      (hasFDerivAt_const t z).prodMk ((hasFDerivAt_const q z).prodMk (hasFDerivAt_id z))
    exact ((hb z hz).1.differentiableAt (by simp)).hasFDerivAt.comp z he
  have hn (z : Vec n) (hz : ‖z‖ < 3) : ‖fderiv ℝ f z‖ ≤ 1 / 2 := by
    rw [(hd z hz).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    exact ((fderiv ℝ g (t,q,z)).le_opNorm (axialInclusion l n w)).trans
      (by rw [axialInclusion_norm]; exact mul_le_mul_of_nonneg_right (hb z hz).2.2 (norm_nonneg _))
  intro z w hz hw
  apply (convex_ball (0 : Vec n) 3).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun x hx => (hd x (by simpa using hx)).differentiableAt)
    (fun x hx => hn x (by simpa using hx)) (by simpa using hw) (by simpa using hz)

private theorem axial_fibre_injOn (h : WitnessAxialSmall C G)
    {t : ℝ} (ht : t ∈ Ioo (1 / 3) 3) (θ : Γ) :
    InjOn (fun z : Vec n => z + G (t, θ, z)) (ball 0 3) := by
  intro z hz w hw he
  have he' : G (t, θ, z) - G (t, θ, w) = -(z - w) := by
    change z + G (t, θ, z) = w + G (t, θ, w) at he
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = (z + G (t,θ,z)) - (w + G (t,θ,w)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have hb := (axial_fibre_bounds h ht θ).2 z w (by simpa using hz) (by simpa using hw)
  rw [he', norm_neg] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hb, norm_nonneg (z-w)]))

/-- Every preimage in the aligned ball is recovered, including preimages away from the smaller
physical target ball. -/
theorem witnessAxialInverse_apply_forward (h : WitnessAxialSmall C G)
    {t : ℝ} (ht : t ∈ Ioo (1 / 3) 3) (θ : Γ) {z : Vec n} (hz : ‖z‖ < 3) :
    witnessAxialInverse G (t, θ, z + G (t, θ, z)) = z :=
  (axial_fibre_injOn h ht θ).leftInvOn_invFunOn (by simpa using hz)

/-- Existence and the exact inverse identity on the physical target ball. -/
theorem witnessAxialInverse_spec (h : WitnessAxialSmall C G)
    {t : ℝ} (ht : t ∈ Ioo (1 / 3) 3) (θ : Γ) {y : Vec n} (hy : ‖y‖ < 2) :
    let z := witnessAxialInverse G (t, θ, y)
    ‖z‖ < 3 ∧ z + G (t, θ, z) = y := by
  let s := closedBall (0 : Vec n) (5 / 2)
  let f := fun z : Vec n => y - G (t, θ, z)
  have hs (z : Vec n) (hz : z ∈ s) : ‖z‖ < 3 := by
    have : ‖z‖ ≤ 5 / 2 := by simpa [s] using hz
    linarith only [this]
  obtain ⟨hval, hlip⟩ := axial_fibre_bounds h ht θ
  have hm : MapsTo f s s := by
    intro z hz
    have hb := norm_sub_le y (G (t,θ,z))
    have hg := hval z (hs z hz)
    simpa only [s, mem_closedBall, dist_zero_right] using
      (show ‖f z‖ ≤ 5 / 2 by dsimp only [f]; linarith only [hb, hg, hy])
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    change dist (y - G (t,θ,z.val)) (y - G (t,θ,w.val)) ≤ _ * dist z.val w.val
    simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using
      hlip z.val w.val (hs _ z.property) (hs _ w.property)
  obtain ⟨z, hz, hfix, _⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (x := 0) (by norm_num [s]) (edist_ne_top _ _)
  have he : z + G (t,θ,z) = y := (eq_sub_iff_add_eq.mp hfix.eq.symm)
  rw [← he, witnessAxialInverse_apply_forward h ht θ (hs z hz)]
  exact ⟨hs z hz, rfl⟩

private theorem nearIdentityEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : E →L[ℝ] E) (hD : ‖D‖ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = ContinuousLinearMap.id ℝ E + D ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 := by
  let u := Units.oneSub (-D) (show ‖-D‖ < 1 by rw [norm_neg]; linarith only [hD])
  let e := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have he : e.toContinuousLinearMap = ContinuousLinearMap.id ℝ E + D := by
    change (u : E →L[ℝ] E) = _
    rw [Units.val_oneSub, sub_neg_eq_add]
    rfl
  refine ⟨e, he, e.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num) ?_⟩
  intro w
  let v := e.symm w
  have hew : v + D v = w := by
    calc
      v + D v = e.toContinuousLinearMap v := by rw [he]; rfl
      _ = w := e.apply_symm_apply _
  have hb := (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have htri := norm_le_add_norm_add v (D v)
  rw [hew] at htri
  change ‖v‖ ≤ 2 * ‖w‖
  linarith only [hb, htri]

/-- The physical inverse is smooth in each chart, with full derivative of norm at most two.
Local smoothness also holds at the boundary of the closed angular core. -/
theorem witnessAxialInverse_chart (h : WitnessAxialSmall C G) (i : Fin C.count)
    (p : ℝ × Vec l × Vec n) (ht : p.1 ∈ Ioo (1 / 3) 3)
    (hq : p.2.1 ∈ closedBall (C.center i) (C.radius i)) (hy : ‖p.2.2‖ < 2) :
    let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
    ContDiffAt ℝ ∞ Z p ∧ ‖fderiv ℝ Z p‖ ≤ 2 := by
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (Coords l n) := Prod.continuousSMul
  let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
  let g := witnessAxialChart A (C.index i) G
  let a : Coords l n := (p.1, p.2.1, Z p)
  obtain ⟨hz, hid⟩ := witnessAxialInverse_spec h ht (A.param (C.index i) p.2.1) hy
  obtain ⟨hg, _, hg'⟩ := h i a ht hq hz
  let I := axialInclusion l n
  let D := I.comp (fderiv ℝ g a)
  have hD : ‖D‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖axialInclusion l n ((fderiv ℝ g a) w)‖ ≤ _
    rw [axialInclusion_norm]
    exact ((fderiv ℝ g a).le_opNorm w).trans (mul_le_mul_of_nonneg_right hg' (norm_nonneg _))
  obtain ⟨e, he, he'⟩ := nearIdentityEquiv D hD
  let F := fun x : Coords l n => x + I (g x)
  have hF (x : Coords l n) : F x = (x.1, x.2.1, x.2.2 + g x) := by
    change (x.1 + 0, x.2.1 + 0, x.2.2 + g x) = _
    simp only [add_zero]
  have ha : F a = p := by
    rw [hF]
    exact Prod.ext rfl (Prod.ext rfl hid)
  have hFs : ContDiffAt ℝ ∞ F a := contDiffAt_id.add (I.contDiff.contDiffAt.comp a hg)
  have hFd : HasFDerivAt F e.toContinuousLinearMap a := by
    rw [he]
    exact (hasFDerivAt_id a).add
      (I.hasFDerivAt.comp a (hg.differentiableAt (by simp)).hasFDerivAt)
  let L := hFs.localInverse hFd (by simp)
  have hL : ContDiffAt ℝ ∞ L p := ha ▸ hFs.to_localInverse hFd (by simp)
  have hLa : L p = a := ha ▸ hFs.localInverse_apply_image hFd (by simp)
  have hLd : HasFDerivAt L e.symm.toContinuousLinearMap p :=
    ha ▸ (hFs.hasStrictFDerivAt hFd (by simp)).to_localInverse.hasFDerivAt
  have hright : ∀ᶠ v in 𝓝 p, F (L v) = v :=
    ha ▸ (hFs.hasStrictFDerivAt hFd (by simp)).eventually_right_inverse
  have hnearT : ∀ᶠ v in 𝓝 p, (L v).1 ∈ Ioo (1 / 3) 3 :=
    hL.continuousAt.fst (isOpen_Ioo.mem_nhds (by change (L p).1 ∈ _; rw [hLa]; exact ht))
  have hnearZ : ∀ᶠ v in 𝓝 p, ‖(L v).2.2‖ < 3 :=
    hL.continuousAt.snd.snd.norm.eventually_lt continuousAt_const (by rwa [hLa])
  have hmatch : Z =ᶠ[𝓝 p] (fun v => (L v).2.2) := by
    filter_upwards [hright, hnearT, hnearZ] with v hv ht' hz'
    calc
      Z v = Z (F (L v)) := congrArg Z hv.symm
      _ = (L v).2.2 := by
        rw [hF]
        exact witnessAxialInverse_apply_forward h ht' _ hz'
  refine ⟨hL.snd.snd.congr_of_eventuallyEq hmatch, ?_⟩
  rw [hmatch.fderiv_eq, hLd.snd.snd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  exact ((norm_snd_le _).trans (norm_snd_le (e.symm w))).trans
    ((e.symm.toContinuousLinearMap.le_opNorm w).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg w)))

/-- Full radial, angular and axial substitution for composition with the aligned graph. -/
theorem witnessAxialInverse_substitution (h : WitnessAxialSmall C G) (i : Fin C.count)
    (p : ℝ × Vec l × Vec n) (ht : p.1 ∈ Ioo (1 / 3) 3)
    (hq : p.2.1 ∈ closedBall (C.center i) (C.radius i)) (hy : ‖p.2.2‖ < 2) :
    let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
    let S := fun x : ℝ × Vec l × Vec n => (x.1, x.2.1, Z x)
    ContDiffAt ℝ ∞ S p ∧ ‖fderiv ℝ S p‖ ≤ 2 := by
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (Coords l n) := Prod.continuousSMul
  obtain ⟨hZ, hDZ⟩ := witnessAxialInverse_chart h i p ht hq hy
  refine ⟨contDiffAt_id.fst.prodMk (contDiffAt_id.snd.fst.prodMk hZ), ?_⟩
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  have hd := (hid.fst.prodMk (hid.snd.fst.prodMk (hZ.differentiableAt (by simp)).hasFDerivAt)).fderiv
  simp only [id_eq] at hd
  rw [hd]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  have hw : ‖w‖ ≤ 2 * ‖w‖ := by linarith only [norm_nonneg w]
  exact norm_prod_le_iff.mpr ⟨(norm_fst_le w).trans hw, norm_prod_le_iff.mpr
    ⟨((norm_fst_le w.2).trans (norm_snd_le w)).trans hw,
      ((fderiv ℝ _ p).le_opNorm w).trans (mul_le_mul_of_nonneg_right hDZ (norm_nonneg w))⟩⟩

end

end Schauder.Analyticity
