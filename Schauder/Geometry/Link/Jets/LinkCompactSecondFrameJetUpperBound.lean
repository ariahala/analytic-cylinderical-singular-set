import Schauder.Geometry.Link.Jets.LinkCompactSecondChartJetUpperBound
import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem continuousAt_finset_sum_secondFrame
    {X ι Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {p : X}
    (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ b ∈ s, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∑ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private theorem continuousAt_finset_prod_secondFrame
    {X ι : Type*} [TopologicalSpace X] {p : X}
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ b ∈ s, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∏ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

-- As in the frame-jet descent proof, use the adjugate formula for inversion.
private theorem continuousAt_projectedChartCoeff_secondFrame
    (A : LinkAtlas l Γ) (i : Fin A.count) {p : Vec l}
    (hp : p ∈ (A.param i).source) (b : Fin l) (a : Fin d) :
    ContinuousAt (fun q => projectedChartCoeff (A.param i) q b a) p := by
  classical
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hnear := x.open_source.mem_nhds hp
  have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt hnear).fderiv_right (by norm_num)
  have hvec (c : Fin l) : ContinuousAt (linkChartVector x c) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single c 1)) p
    exact (hD.clm_apply contDiffAt_const).continuousAt
  have hg (c e : Fin l) : ContinuousAt (fun q => g q c e) p :=
    (hvec c).inner (hvec e)
  have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
      (hM : ∀ c e, ContinuousAt (fun q => M q c e) p) :
      ContinuousAt (fun q => (M q).det) p := by
    let summand (q : Vec l) (σ : Equiv.Perm (Fin l)) : ℝ :=
      Equiv.Perm.sign σ • ∏ c : Fin l, M q (σ c) c
    have hsummand (σ : Equiv.Perm (Fin l)) :
        ContinuousAt (fun q => summand q σ) p := by
      let factor (c : Fin l) (q : Vec l) : ℝ := M q (σ c) c
      have hterm : ContinuousAt (fun q => ∏ c : Fin l, factor c q) p :=
        continuousAt_finset_prod_secondFrame Finset.univ factor (fun c _ => hM (σ c) c)
      have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
        continuousAt_const
      apply (hsign.mul hterm).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun q => by
        simp only [summand, factor, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
    simp only [Matrix.det_apply]
    change ContinuousAt (fun q => ∑ σ : Equiv.Perm (Fin l), summand q σ) p
    exact continuousAt_finset_sum_secondFrame Finset.univ (fun σ q => summand q σ)
      (fun σ _ => hsummand σ)
  have hadj (c e : Fin l) : ContinuousAt (fun q => (g q).adjugate c e) p := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ ?_
    intro r s
    by_cases hr : r = e
    · let row : Fin l → ℝ := Pi.single c 1
      change ContinuousAt (fun q => ((g q).updateRow e row) r s) p
      have hconst : ContinuousAt (fun _ : Vec l => row s) p := continuousAt_const
      simpa [Matrix.updateRow, Function.update, hr] using hconst
    · simpa [Matrix.updateRow, Function.update, hr, Ne.symm hr] using hg r s
  have hne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
    (hdet g hg).inv₀ hne
  have hinv (c : Fin l) : ContinuousAt (fun q => (g q)⁻¹ b c) p := by
    change ContinuousAt (fun q => Ring.inverse (g q).det * (g q).adjugate b c) p
    have h : ContinuousAt (fun q => (g q).det⁻¹ * (g q).adjugate b c) p :=
      hrecip.mul (hadj b c)
    simpa only [Ring.inverse_eq_inv'] using h
  let E : Vec d := EuclideanSpace.single a 1
  refine continuousAt_finset_sum_secondFrame Finset.univ (fun (c : Fin l) q =>
    (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) ?_
  intro c _
  exact (hinv c).mul ((hvec c).inner continuousAt_const)

/-- On a compact chart piece, ordinary derivatives through order two control every second projected-frame component. -/
theorem LinkAtlas.exists_norm_linkFrameJet_two_le_ambient_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKsub : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ∀ a : Fin 2 → Fin d,
        let F := fun x : Vec l => (u.val ((A.param i) x)).val
        ‖linkFrameJet (A.param i) u.val 2 a p‖ ≤
          C * (‖F p‖ + ‖fderiv ℝ F p‖ + ‖fderiv ℝ (fderiv ℝ F) p‖) := by
  classical
  obtain ⟨C, hC, hcoord⟩ :=
    A.exists_norm_linkChartJet_two_le_ambient_on_compact hsphere i K hK hKsub
  let x := A.param i
  have hentry (j : Fin l × Fin d) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ K, ‖projectedChartCoeff x p j.1 j.2‖ ≤ c := by
    let g (p : Vec l) : ℝ := ‖projectedChartCoeff x p j.1 j.2‖
    have hg : ContinuousOn g K := fun p hp =>
      (continuousAt_projectedChartCoeff_secondFrame A i (hKsub hp) j.1 j.2).norm.continuousWithinAt
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hentry
  let B : ℝ := ∑ j : Fin l × Fin d, c j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hc j
  have hcoeff {p : Vec l} (hp : p ∈ K) (b : Fin l) (a : Fin d) :
      ‖projectedChartCoeff x p b a‖ ≤ B :=
    (hcb (b, a) p hp).trans
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ (b, a)))

  let N : ℝ := Fintype.card (Fin 2 → Fin l)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * (B * B * C), mul_nonneg hN (mul_nonneg (mul_nonneg hB hB) hC), ?_⟩
  intro u p hp a
  let F : Vec l → Vec d := fun q => (u.val (x q)).val
  let T : ℝ := ‖F p‖ + ‖fderiv ℝ F p‖ + ‖fderiv ℝ (fderiv ℝ F) p‖
  change ‖linkFrameJet x u.val 2 a p‖ ≤ N * (B * B * C) * T
  have hderiv : ‖fderiv ℝ (fderiv ℝ F) p‖ + ‖fderiv ℝ F p‖ ≤ T := by
    dsimp only [T]
    linarith only [norm_nonneg (F p)]
  have hjet (I : Fin 2 → Fin l) : ‖linkChartJet x u.val 2 p I‖ ≤ C * T :=
    (hcoord u p hp I).trans (mul_le_mul_of_nonneg_left hderiv hC)
  unfold linkFrameJet
  calc
    _ ≤ ∑ I : Fin 2 → Fin l,
        ‖(∏ b : Fin 2, projectedChartCoeff x p (I b) (a b)) •
          linkChartJet x u.val 2 p I‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2 → Fin l, B * B * (C * T) := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [Fin.prod_univ_two, norm_smul, norm_mul]
      have hw :
          ‖projectedChartCoeff x p (I 0) (a 0)‖ *
            ‖projectedChartCoeff x p (I 1) (a 1)‖ ≤ B * B :=
        mul_le_mul (hcoeff hp (I 0) (a 0)) (hcoeff hp (I 1) (a 1)) (norm_nonneg _) hB
      exact mul_le_mul hw (hjet I) (norm_nonneg _) (mul_nonneg hB hB)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      ring

end

end Schauder
