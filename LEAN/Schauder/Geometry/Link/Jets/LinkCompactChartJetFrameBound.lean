import Schauder.Geometry.Link.Jets.LinkChartJetFrameBound

namespace Schauder

open scoped BigOperators

/-- On a compact subset of a chart source, the projected ambient frame controls every coordinate component of a covariant jet. -/
theorem LinkAtlas.exists_norm_linkChartJet_le_frameNorm_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) (j : ℕ) (K : Set (Vec l))
    (hK : IsCompact K) (hKsource : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ∀ I : Fin j → Fin l,
        ‖linkChartJet (A.param i) u.val j p I‖ ≤
          C * Real.sqrt (∑ a : (Fin j → Fin d),
            ‖linkFrameJet (A.param i) u.val j a p‖ ^ 2) := by
  let f (p : Vec l) := ((A.param i) p).val
  have hcont (v : Fin l) :
      ContinuousOn (fun p => linkChartVector (A.param i) v p) K := by
    intro p hp
    have hf : ContDiffAt ℝ 1 f p :=
      (A.smooth_param i 1).contDiffAt
        ((A.param i).open_source.mem_nhds (hKsource hp))
    have hD : ContinuousAt (fderiv ℝ f) p := by
      first
      | exact hf.continuousAt_fderiv (by norm_num)
      | exact hf.continuousAt_fderiv
      | exact (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    change ContinuousWithinAt
      (fun q => fderiv ℝ f q (EuclideanSpace.single v 1)) K p
    exact (hD.clm_apply continuousAt_const).continuousWithinAt
  have hbdd (v : Fin l) :
      BddAbove ((fun p => ‖linkChartVector (A.param i) v p‖) '' K) :=
    (hK.image_of_continuousOn (hcont v).norm).bddAbove
  choose M hM using hbdd
  let B : ℝ := 1 + ∑ v : Fin l, |M v|
  have hsum : 0 ≤ ∑ v : Fin l, |M v| :=
    Finset.sum_nonneg fun v _ => abs_nonneg (M v)
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith only [hsum]
  have hvec (p : Vec l) (hp : p ∈ K) (v : Fin l) :
      ‖linkChartVector (A.param i) v p‖ ≤ B := by
    calc
      _ ≤ M v := hM v (Set.mem_image_of_mem _ hp)
      _ ≤ |M v| := le_abs_self _
      _ ≤ ∑ w : Fin l, |M w| :=
        Finset.single_le_sum (fun w _ => abs_nonneg (M w)) (Finset.mem_univ v)
      _ ≤ B := by
        dsimp only [B]
        linarith
  refine ⟨B ^ j, pow_nonneg (zero_le_one.trans hB) _, ?_⟩
  intro u p hp I
  have hprod :
      (∏ b : Fin j, ‖linkChartVector (A.param i) (I b) p‖) ≤ B ^ j := by
    calc
      _ ≤ ∏ _b : Fin j, B :=
        Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) (fun b _ => hvec p hp (I b))
      _ = B ^ j := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (A.norm_linkChartJet_le_frameNorm u i ⟨p, hKsource hp⟩ j I).trans
    (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _))

end Schauder
