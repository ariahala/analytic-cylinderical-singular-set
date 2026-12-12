import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticClosedSubmodule
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Holder.Normed

/-! Analyticity in a Hölder norm from analytic value and derivative fields. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Set TauCeti
open scoped BoundedContinuousFunction ContDiff NNReal Topology

noncomputable section

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 90000

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private abbrev JetPair (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))

private def jetPairSubmodule (K : Set E) : Submodule ℝ (JetPair K F) where
  carrier := {u | ∃ g : E → F, ∀ x : K, g x = u.1 x ∧ HasFDerivAt g (u.2 x) x}
  zero_mem' := ⟨fun _ => 0, fun x => ⟨rfl, hasFDerivAt_const _ _⟩⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨fun x => f x + g x, fun x => ⟨?_, ?_⟩⟩
    · change f x + g x = u.1 x + v.1 x
      rw [(hf x).1, (hg x).1]
    · exact (hf x).2.add (hg x).2
  smul_mem' := by
    rintro a u ⟨f, hf⟩
    refine ⟨fun x => a • f x, fun x => ⟨?_, ?_⟩⟩
    · change a • f x = a • u.1 x
      rw [(hf x).1]
    · exact (hf x).2.const_smul a

private theorem holderOnWith_of_derivative_bound {K : Set E} (hK : Convex ℝ K)
    {α N₀ N₁ : ℝ≥0} (hα : α ≤ 1) {f : E → F}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hVal : ∀ x ∈ K, ‖f x‖ ≤ N₀) (hDeriv : ∀ x ∈ K, ‖fderiv ℝ f x‖₊ ≤ N₁) :
    HolderOnWith (N₁ + 2 * N₀) α f K :=
  (hK.lipschitzOnWith_of_nnNorm_fderiv_le hf hDeriv).holderOnWith_of_norm_le hVal hα

private theorem holderWith_jetPairValue {K : Set E} (hK : Convex ℝ K)
    {α : ℝ≥0} (hα : α ≤ 1) (u : jetPairSubmodule (F := F) K) :
    HolderWith (‖u.val.2‖₊ + 2 * ‖u.val.1‖₊) α u.val.1 := by
  obtain ⟨f, hf⟩ := u.property
  let N₀ : ℝ≥0 := ‖u.val.1‖₊
  let N₁ : ℝ≥0 := ‖u.val.2‖₊
  have hVal (x : E) (hx : x ∈ K) : ‖f x‖ ≤ N₀ := by
    have he : f x = u.val.1 (⟨x, hx⟩ : K) := (hf ⟨x, hx⟩).1
    rw [he]
    exact norm_coe_le_norm u.val.1 ⟨x, hx⟩
  have hDeriv (x : E) (hx : x ∈ K) : ‖fderiv ℝ f x‖₊ ≤ N₁ := by
    have he : fderiv ℝ f x = u.val.2 (⟨x, hx⟩ : K) := (hf ⟨x, hx⟩).2.fderiv
    rw [he]
    exact nnNorm_coe_le_nnNorm u.val.2 ⟨x, hx⟩
  have hHolder := holderOnWith_of_derivative_bound hK hα (fun x hx => (hf ⟨x, hx⟩).2.differentiableAt)
    hVal hDeriv
  have hRestrict : HolderWith (N₁ + 2 * N₀) α (fun p : K => f p.val) :=
    fun x y => hHolder x.val x.property y.val y.property
  have hEq : (fun p : K => f p.val) = (u.val.1 : K → F) := funext fun p => (hf p).1
  exact hEq ▸ hRestrict

private def jetPairValueL {K : Set E} (hK : Convex ℝ K) {α : ℝ≥0} (hα : α ≤ 1) :
    jetPairSubmodule (F := F) K →ₗ[ℝ] HolderSpace α K F where
  toFun u := HolderSpace.ofBoundedContinuousFunction u.val.1 (holderWith_jetPairValue hK hα u).memHolder
  map_add' _ _ := HolderSpace.ext fun _ => rfl
  map_smul' _ _ := HolderSpace.ext fun _ => rfl

private theorem norm_jetPairValueL_le {K : Set E} (hK : Convex ℝ K) {α : ℝ≥0} (hα : α ≤ 1)
    (u : jetPairSubmodule (F := F) K) : ‖jetPairValueL hK hα u‖ ≤ 4 * ‖u.val‖ := by
  have hBound : ‖jetPairValueL hK hα u‖ ≤
      ‖u.val.1‖ + ((‖u.val.2‖₊ + 2 * ‖u.val.1‖₊ : ℝ≥0) : ℝ) :=
    HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _)
      (fun x => norm_coe_le_norm u.val.1 x) (holderWith_jetPairValue hK hα u)
  have hFst : ‖u.val.1‖ ≤ ‖u.val‖ := _root_.norm_fst_le u.val
  have hSnd : ‖u.val.2‖ ≤ ‖u.val‖ := _root_.norm_snd_le u.val
  push_cast [coe_nnNorm] at hBound
  linarith

variable [CompleteSpace F]

section ClosureExtension

variable {M Y : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def closureInclusion (S : Submodule ℝ M) : S →L[ℝ] S.topologicalClosure :=
  ⟨Submodule.inclusion S.le_topologicalClosure, by
    change Continuous (fun u : S => (⟨u.val, S.le_topologicalClosure u.property⟩ : S.topologicalClosure))
    exact continuous_subtype_val.subtype_mk _⟩

private theorem extend_closureInclusion_apply (S : Submodule ℝ M) (J : S →L[ℝ] Y) (u : S) :
    J.extend (closureInclusion S) (Submodule.inclusion S.le_topologicalClosure u) = J u := by
  have hDense : DenseRange (closureInclusion S) := (denseRange_inclusion_iff S.le_topologicalClosure).mpr subset_rfl
  have hIsom : Isometry (closureInclusion S) := fun _ _ => rfl
  exact J.extend_eq hDense hIsom.isUniformInducing u

end ClosureExtension

private def jetPairValueCLM {K : Set E} (hK : Convex ℝ K) {α : ℝ≥0} (hα : α ≤ 1) :
    jetPairSubmodule (F := F) K →L[ℝ] HolderSpace α K F := by
  let _ : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (JetPair K F) := inferInstanceAs
    (NormedAddCommGroup ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))))
  let _ : NormedSpace ℝ (JetPair K F) := Prod.normedSpace
  let S := jetPairSubmodule (F := F) K
  let _ : NormedAddCommGroup S := Submodule.normedAddCommGroup S
  let _ : NormedSpace ℝ S := Submodule.normedSpace S
  let J₀ : S →ₗ[ℝ] HolderSpace α K F := jetPairValueL (F := F) hK hα
  have hBound (u : S) : ‖J₀ u‖ ≤ 4 * ‖u‖ := norm_jetPairValueL_le hK hα u
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := S) (F := HolderSpace α K F) J₀ 4 hBound

private theorem exists_jetPairValueClosureL {K : Set E} (hK : Convex ℝ K)
    {α : ℝ≥0} (hα : α ≤ 1) :
    let S := jetPairSubmodule (E := E) (F := F) K
    ∃ L : S.topologicalClosure →L[ℝ] HolderSpace α K F,
      ∀ (u : S) (x : K), L (Submodule.inclusion S.le_topologicalClosure u) x = u.val.1 x := by
  intro S
  let _ : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (JetPair K F) := inferInstanceAs
    (NormedAddCommGroup ((K →ᵇ F) × (K →ᵇ (E →L[ℝ] F))))
  let _ : NormedSpace ℝ (JetPair K F) := Prod.normedSpace
  let _ : NormedAddCommGroup S := Submodule.normedAddCommGroup S
  let _ : NormedSpace ℝ S := Submodule.normedSpace S
  let _ : NormedAddCommGroup S.topologicalClosure := Submodule.normedAddCommGroup S.topologicalClosure
  let _ : NormedSpace ℝ S.topologicalClosure := Submodule.normedSpace S.topologicalClosure
  let J : S →L[ℝ] HolderSpace α K F := jetPairValueCLM (F := F) hK hα
  refine ⟨J.extend (closureInclusion S), fun u x => ?_⟩
  have he : J.extend (closureInclusion S) (Submodule.inclusion S.le_topologicalClosure u) = J u :=
    extend_closureInclusion_apply S J u
  rw [he]; rfl

set_option maxHeartbeats 1000000 in
/-- The Hölder-valued representative of an analytic family is analytic on
the entire given open set if its values and a compatible first derivative
are analytic in the uniform field norms. -/
theorem exists_analyticOnNhd_holderField_of_jetPair {K : Set E} (hK : Convex ℝ K)
    {α : ℝ≥0} (hα : α ≤ 1) {s : Set Z} (hs : IsOpen s)
    (f : Z → K →ᵇ F) (D : Z → K →ᵇ (E →L[ℝ] F))
    (hf : AnalyticOnNhd ℝ f s) (hD : AnalyticOnNhd ℝ D s)
    (hRep : ∀ b ∈ s, ∃ g : E → F, ∀ x : K, g x = f b x ∧ HasFDerivAt g (D b x) x) :
    ∃ U : Z → HolderSpace α K F, AnalyticOnNhd ℝ U s ∧ ∀ b ∈ s, ∀ x, U b x = f b x := by
  classical
  let _ : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let S := jetPairSubmodule (E := E) (F := F) K
  let T := S.topologicalClosure
  obtain ⟨L, hL⟩ := exists_jetPairValueClosureL (F := F) hK hα
  have hMember (b : Z) (hb : b ∈ s) : (f b, D b) ∈ S := hRep b hb
  let V (b : Z) : T := if hb : b ∈ s then ⟨(f b, D b), S.le_topologicalClosure (hMember b hb)⟩ else 0
  have hEval (b : Z) (hb : b ∈ s) : (V b).val = (f b, D b) := by
    rw [show V b = ⟨(f b, D b), S.le_topologicalClosure (hMember b hb)⟩ from dite_eq_left hb]
  have hAnalytic : AnalyticOnNhd ℝ V s := by
    intro b hb
    apply analyticAt_of_eventuallyEq_subtype_val T S.isClosed_topologicalClosure ((hf b hb).prod (hD b hb))
    filter_upwards [hs.mem_nhds hb] with z hz
    exact hEval z hz
  refine ⟨L ∘ V, fun b hb => (L.analyticAt (V b)).comp (hAnalytic b hb), ?_⟩
  intro b hb x
  let u : S := ⟨(f b, D b), hMember b hb⟩
  have he : V b = Submodule.inclusion S.le_topologicalClosure u := Subtype.ext (hEval b hb)
  change L (V b) x = f b x
  rw [he]
  exact hL u x

/-- Consecutive analytic uniform jets of a spatially smooth family give an
analytic Hölder representative of each jet on the same convex chart core. -/
theorem exists_analyticOnNhd_holderJet_of_uniformJets {K : Set E} (hK : Convex ℝ K)
    {α : ℝ≥0} (hα : α ≤ 1) {s : Set Z} (hs : IsOpen s) (g : s → E → F)
    (hSmooth : ∀ (b : s) (p : K), ContDiffAt ℝ ∞ (g b) p.val)
    (hJets : ∀ j : ℕ, ∃ U : Z → K →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F,
      AnalyticOnNhd ℝ U s ∧ ∀ (b : s) (p : K), U b.val p = iteratedFDeriv ℝ j (g b) p.val)
    (j : ℕ) :
    ∃ U : Z → HolderSpace α K (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F),
      AnalyticOnNhd ℝ U s ∧ ∀ (b : s) (p : K), U b.val p = iteratedFDeriv ℝ j (g b) p.val := by
  obtain ⟨U, hU, hUeq⟩ := hJets j
  obtain ⟨W, hW, hWeq⟩ := hJets (j + 1)
  let C := ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F
  let C' := ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) F
  let _ : NormedAddCommGroup C := ContinuousMultilinearMap.normedAddCommGroup'
  let _ : NormedAddCommGroup C' := ContinuousMultilinearMap.normedAddCommGroup'
  let _ : NormedAddCommGroup (E →L[ℝ] C) := ContinuousLinearMap.toNormedAddCommGroup
  let curry : C' →L[ℝ] (E →L[ℝ] C) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  let L : (K →ᵇ C') →L[ℝ] K →ᵇ (E →L[ℝ] C) := curry.compLeftContinuousBounded K
  let D (b : Z) := L (W b)
  have hD : AnalyticOnNhd ℝ D s := by
    intro b hb
    have hL : AnalyticAt ℝ (fun w => L w) (W b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := K →ᵇ C') (F := K →ᵇ (E →L[ℝ] C)) L (W b)
    exact hL.comp (hW b hb)
  refine (exists_analyticOnNhd_holderField_of_jetPair hK hα hs U D hU hD ?_).imp ?_
  · intro b hb
    let b' : s := ⟨b, hb⟩
    refine ⟨iteratedFDeriv ℝ j (g b'), fun p => ⟨(hUeq b' p).symm, ?_⟩⟩
    have he : D b p = fderiv ℝ (iteratedFDeriv ℝ j (g b')) p.val := by
      change curry (W b p) = _
      rw [hWeq b' p, fderiv_iteratedFDeriv]; rfl
    rw [he]
    have hFin : ContDiffAt ℝ (j + 1 : ℕ) (g b') p.val := (hSmooth b' p).of_le (by simp)
    exact (hFin.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_self j)).hasFDerivAt
  · rintro V ⟨hV, hVeq⟩
    exact ⟨hV, fun b p => (hVeq b b.property p).trans (hUeq b p)⟩

end
end Schauder.Analyticity
