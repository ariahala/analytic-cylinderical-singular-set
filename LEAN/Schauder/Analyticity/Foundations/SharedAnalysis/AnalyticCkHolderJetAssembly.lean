import Mathlib.Analysis.Normed.Operator.Banach
import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticClosedSubmodule
import TauCeti.Analysis.Holder.OpenSet

/-! # Assembling an analytic chart field from its analytic spatial jets -/

namespace Schauder.Analyticity

open Filter Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff NNReal Topology

variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {k : ℕ} {α : ℝ≥0}

private abbrev HolderJetTarget (k : ℕ) (α : ℝ≥0) (Ω : Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (∀ i : Fin (k + 1), Ω →ᵇ (E [×i.val]→L[ℝ] F)) × HolderSpace α Ω (E [×k]→L[ℝ] F)

private noncomputable def holderJetEmbedding (k : ℕ) (α : ℝ≥0) (Ω : Opens E) :
    CkHolderSpaceOn k α Ω F →L[ℝ] HolderJetTarget k α Ω F :=
  (ContinuousLinearMap.pi fun i => CkHolderSpaceOn.iteratedFDerivL i).prod
    CkHolderSpaceOn.iteratedFDerivHolderL

omit [CompleteSpace F] in
private theorem norm_le_holderJetEmbedding (Ω : Opens E) (f : CkHolderSpaceOn k α Ω F) :
    ‖f‖ ≤ ((k : ℝ) + 2) * ‖holderJetEmbedding k α Ω f‖ := by
  let g : HolderJetTarget k α Ω F := holderJetEmbedding k α Ω f
  have hDeriv (i : Fin (k + 1)) : ‖f.iteratedFDeriv i‖ ≤ ‖g‖ := by
    have h := (norm_le_pi_norm g.1 i).trans (norm_fst_le g)
    simpa only [g, holderJetEmbedding, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      CkHolderSpaceOn.iteratedFDerivL_apply] using h
  have hHolder : (nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) : ℝ) ≤ ‖g‖ := by
    have hTop : ‖f.iteratedFDerivHolder‖ ≤ ‖g‖ := by
      simpa only [g, holderJetEmbedding, ContinuousLinearMap.prod_apply,
        CkHolderSpaceOn.iteratedFDerivHolderL_apply] using norm_snd_le g
    refine le_trans ?_ hTop
    rw [← CkHolderSpaceOn.coe_iteratedFDerivHolder, HolderSpace.norm_def]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [CkHolderSpaceOn.norm_eq]
  calc
    _ ≤ (∑ _i : Fin (k + 1), ‖g‖) + ‖g‖ :=
      add_le_add (Finset.sum_le_sum fun i _ => hDeriv i) hHolder
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, g]
      ring

private theorem analyticAt_of_eventuallyEq_clm_of_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (I : X →L[ℝ] Y) (N : ℝ≥0) (hbound : ∀ w, ‖w‖ ≤ (N : ℝ) * ‖I w‖)
    {f : Z → X} {z : Z} {G : Z → Y} (hG : AnalyticAt ℝ G z)
    (hEq : (fun b => I (f b)) =ᶠ[𝓝 z] G) : AnalyticAt ℝ f z := by
  have hI : AntilipschitzWith N I := I.antilipschitz_of_bound hbound
  have hClosed : IsClosed (I.range : Set Y) :=
    hI.isClosed_range I.uniformContinuous
  let e := I.equivRange hI.injective hClosed
  let f' (b : Z) := e (f b)
  have ha : AnalyticAt ℝ f' z := analyticAt_of_eventuallyEq_subtype_val I.range hClosed hG hEq
  have h := (e.symm.toContinuousLinearMap.analyticAt (f' z)).comp ha
  exact h.congr (.of_forall fun b => e.symm_apply_apply (f b))

set_option maxHeartbeats 650000 in
private theorem analyticAt_of_holderJetEmbedding {Ω : Opens E} {f : Z → CkHolderSpaceOn k α Ω F}
    {z : Z} {G : Z → HolderJetTarget k α Ω F} (hG : AnalyticAt ℝ G z)
    (hEq : (fun b => holderJetEmbedding k α Ω (f b)) =ᶠ[𝓝 z] G) : AnalyticAt ℝ f z := by
  let N : ℝ≥0 := ⟨(k : ℝ) + 2, by positivity⟩
  let X := CkHolderSpaceOn k α Ω F
  let Y := HolderJetTarget k α Ω F
  let I : X →L[ℝ] Y := holderJetEmbedding k α Ω
  have hB (w : X) : ‖w‖ ≤ (N : ℝ) * ‖I w‖ := norm_le_holderJetEmbedding (k := k) (α := α) (F := F) Ω w
  have hEq' : (fun b => I (f b)) =ᶠ[𝓝 z] G := hEq
  exact analyticAt_of_eventuallyEq_clm_of_bound (X := X) (Y := Y) (f := f) (z := z) (G := G) I N hB hG hEq'

/-- Analytic finite Hölder jets of a spatially `C^k` family give an analytic
`C^{k,α}` field on every open subset of the set carrying the jets. -/
theorem exists_analytic_holderChartField_of_jets (Ω : Opens E) {K : Set E}
    (hΩK : (Ω : Set E) ⊆ K) {U : Set Z} (hU : IsOpen U) (g : U → E → F)
    (hg : ∀ b : U, ContDiffOn ℝ k (g b) Ω)
    (J : Z → ∀ i : Fin (k + 1), HolderSpace α K (E [×i.val]→L[ℝ] F))
    (hJ : AnalyticOnNhd ℝ J U)
    (hRep : ∀ (b : U) (p : K) (i : Fin (k + 1)),
      J b.val i p = iteratedFDeriv ℝ i.val (g b) p.val) :
    ∃ V : Z → CkHolderSpaceOn k α Ω F,
      AnalyticOnNhd ℝ V U ∧ ∀ (b : U) (p : Ω), V b.val p = g b p.val := by
  classical
  let ι (p : Ω) : K := ⟨p.val,hΩK p.property⟩
  have hi : LipschitzWith 1 ι := Isometry.lipschitzWith (fun _ _ => rfl)
  let R (i : Fin (k + 1)) :
      HolderSpace α K (E [×i.val]→L[ℝ] F) →L[ℝ] HolderSpace α Ω (E [×i.val]→L[ℝ] F) :=
    HolderSpace.compLipschitzL ι hi
  let T (i : Fin (k + 1)) :
      (∀ j : Fin (k + 1), HolderSpace α K (E [×j.val]→L[ℝ] F)) →L[ℝ]
        HolderSpace α Ω (E [×i.val]→L[ℝ] F) := (R i).comp (ContinuousLinearMap.proj i)
  let L : (∀ i : Fin (k + 1), HolderSpace α K (E [×i.val]→L[ℝ] F)) →L[ℝ] HolderJetTarget k α Ω F :=
    (ContinuousLinearMap.pi fun i => HolderSpace.toBoundedContinuousFunctionCLM.comp (T i)).prod
      (T (Fin.last k))
  have hFields (b : U) (i : Fin (k + 1)) (p : Ω) :
      T i (J b.val) p = iteratedFDeriv ℝ i.val (g b) p.val := by
    change R i (J b.val i) p = _
    rw [HolderSpace.compLipschitzL_apply]
    exact hRep b (ι p) i
  have hLift (b : U) : ∃ f : CkHolderSpaceOn k α Ω F, (∀ p : Ω, f p = g b p.val) ∧
      holderJetEmbedding k α Ω f = L (J b.val) := by
    have hBounds : ∀ i ≤ k, ∃ M, ∀ p : Ω, ‖iteratedFDeriv ℝ i (g b) p.val‖ ≤ M := by
      intro i hi'
      let j : Fin (k + 1) := ⟨i,Nat.lt_succ_of_le hi'⟩
      refine ⟨‖(T j (J b.val)).toBoundedContinuousFunction‖,?_⟩
      intro p
      rw [← hFields b j p]
      exact (T j (J b.val)).toBoundedContinuousFunction.norm_coe_le_norm p
    have hTop : MemHolder α (fun p : Ω => iteratedFDeriv ℝ k (g b) p.val) := by
      have he : (fun p : Ω => iteratedFDeriv ℝ k (g b) p.val) =
          (T (Fin.last k) (J b.val) : Ω → E [×k]→L[ℝ] F) :=
        funext fun p => (hFields b (Fin.last k) p).symm
      rw [he]
      exact (T (Fin.last k) (J b.val)).memHolder
    let f := CkHolderSpaceOn.ofContDiffOn (g b) (hg b) hBounds hTop
    refine ⟨f,fun p => CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _,?_⟩
    have hJet (i : Fin (k + 1)) (p : Ω) : f.iteratedFDeriv i p = T i (J b.val) p :=
      (CkHolderSpaceOn.iteratedFDeriv_ofContDiffOn _ _ _ _ i p).trans (hFields b i p).symm
    apply Prod.ext
    · funext i
      apply BoundedContinuousFunction.ext
      intro p
      simpa only [holderJetEmbedding, L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, HolderSpace.toBoundedContinuousFunctionCLM_apply,
        HolderSpace.coe_toBoundedContinuousFunction, CkHolderSpaceOn.iteratedFDerivL_apply] using hJet i p
    · apply HolderSpace.ext
      intro p
      change f.iteratedFDerivHolder p = T (Fin.last k) (J b.val) p
      rw [CkHolderSpaceOn.coe_iteratedFDerivHolder]
      exact hJet (Fin.last k) p
  choose f hf hEmb using hLift
  let V (b : Z) := if hb : b ∈ U then f ⟨b,hb⟩ else 0
  refine ⟨V,?_,?_⟩
  · intro b hb
    have hL₀ : AnalyticAt ℝ (⇑L) (J b) :=
      @ContinuousLinearMap.analyticAt ℝ _ (∀ i : Fin (k + 1), HolderSpace α K (E [×i.val]→L[ℝ] F)) _ _
        (HolderJetTarget k α Ω F) _ _ L (J b)
    have hL : AnalyticAt ℝ (L ∘ J) b := hL₀.comp (hJ b hb)
    apply analyticAt_of_holderJetEmbedding hL
    filter_upwards [hU.mem_nhds hb] with b' hb'
    simpa only [V,dite_eq_left hb',Function.comp_apply] using hEmb ⟨b',hb'⟩
  · intro b p
    simpa only [V,dite_eq_left b.property] using hf b p

end Schauder.Analyticity
