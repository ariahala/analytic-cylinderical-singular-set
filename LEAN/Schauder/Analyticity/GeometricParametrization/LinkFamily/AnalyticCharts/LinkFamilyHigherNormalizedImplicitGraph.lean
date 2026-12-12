import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherImplicitGraphLocal

/-! # The higher implicit-function argument in normalized height coordinates -/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff Topology

noncomputable section

variable {E S S' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup S'] [NormedSpace ℝ S'] [CompleteSpace S']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

private def normalizedHeightRemainderL (π : S →L[ℝ] E) (I : E →L[ℝ] S)
    (hI : ∀ a, π (I a) = a) : S →L[ℝ] π.ker :=
  (ContinuousLinearMap.id ℝ S - I.comp π).codRestrict π.ker fun w => by
    change π (w - I (π w)) = 0
    rw [map_sub, hI, sub_self]

private def normalizedHeightCoordinatesL (π : S →L[ℝ] E) (I : E →L[ℝ] S) :
    E × π.ker →L[ℝ] S :=
  I.comp (ContinuousLinearMap.fst ℝ E π.ker) +
    π.ker.subtypeL.comp (ContinuousLinearMap.snd ℝ E π.ker)

/-- A lift in a stronger norm is analytic at this parameter when the high
projected equation is compatible near the lifted height and the low
complementary inverse has higher regularity. -/
theorem analyticAt_of_normalizedProjectedGraph_of_solution_regular
    (π : S →L[ℝ] E) (π' : S' →L[ℝ] E) (I : E →L[ℝ] S) (I' : E →L[ℝ] S')
    (hI : ∀ a, π (I a) = a) (hI' : ∀ a, π' (I' a) = a)
    (i : S' →L[ℝ] S) (j : Y' →L[ℝ] Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (hπ : ∀ w, π (i w) = π' w) (hcommI : ∀ a, i (I' a) = I a)
    (M : S → Y) (M' : S' → Y') (V : E → S) (V' : E → S') (b : E)
    (hV : ∀ᶠ a in 𝓝 b, i (V' a) = V a) (hParam : ∀ᶠ a in 𝓝 b, π (V a) = a)
    (hUnique : ∀ᶠ w in 𝓝 (V b), M w = 0 → w = V (π w))
    (hcomm : ∀ᶠ w in 𝓝 (V' b), j (M' w) = M (i w))
    (hSol : M (V b) = 0) (hM : DifferentiableAt ℝ M (V b)) (hM' : AnalyticAt ℝ M' (V' b))
    (hL : Function.Bijective ((fderiv ℝ M (V b)).comp π.ker.subtypeL))
    (hregular : ∀ (x : π.ker) (y : Y'), (fderiv ℝ M (V b)) x.val = j y → ∃ w, i w = x.val) :
    AnalyticAt ℝ V' b := by
  let X := π.ker
  let X' := π'.ker
  let _ : CompleteSpace X' := π'.isClosed_ker.completeSpace_coe
  let e : X' →L[ℝ] X := (i.comp X'.subtypeL).codRestrict X fun w => by
    change π (i w.val) = 0
    exact (hπ w.val).trans w.property
  let R := normalizedHeightRemainderL π I hI
  let R' := normalizedHeightRemainderL π' I' hI'
  let C := normalizedHeightCoordinatesL π I
  let C' := normalizedHeightCoordinatesL π' I'
  let H := R ∘ V
  let H' := R' ∘ V'
  have he (w : X') : (e w).val = i w.val := rfl
  have hR (w : S) : (R w).val = w - I (π w) := rfl
  have hR' (w : S') : (R' w).val = w - I' (π' w) := rfl
  have hC (a : E) (w : X) : C (a, w) = I a + w.val := rfl
  have hC' (a : E) (w : X') : C' (a, w) = I' a + w.val := rfl
  have hπC (a : E) (w : X) : π (C (a, w)) = a := by
    rw [hC, map_add, hI, show π w.val = 0 from w.property, add_zero]
  have hCH (a : E) (ha : π (V a) = a) : C (a, H a) = V a := by
    change C (a, R (V a)) = _
    rw [hC, hR, ha]
    abel
  have hCH' (a : E) (ha : π' (V' a) = a) : C' (a, H' a) = V' a := by
    change C' (a, R' (V' a)) = _
    rw [hC', hR', ha]
    abel
  have hParam' : ∀ᶠ a in 𝓝 b, π' (V' a) = a := by
    filter_upwards [hParam, hV] with a ha hVa
    rw [← hπ, hVa, ha]
  have hH : ∀ᶠ a in 𝓝 b, e (H' a) = H a := by
    filter_upwards [hV] with a ha
    apply Subtype.ext
    change (e (R' (V' a))).val = (R (V a)).val
    rw [he, hR', hR, map_sub, hcommI, ← hπ, ha]
  have heinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact hi (congrArg Subtype.val h)
  let F := M ∘ C
  let F' := M' ∘ C'
  have hFb : F (b, H b) = 0 := by
    change M (C (b, H b)) = 0
    rw [hCH b hParam.self_of_nhds, hSol]
  have hF' : AnalyticAt ℝ F' (b, H' b) :=
    (show AnalyticAt ℝ M' (C' (b, H' b)) by rw [hCH' b hParam'.self_of_nhds]; exact hM').comp
      (C'.analyticAt _)
  have hFC := (show HasFDerivAt M (fderiv ℝ M (V b)) (C (b, H b)) by
    rw [hCH b hParam.self_of_nhds]
    exact hM.hasFDerivAt).comp (b, H b) C.hasFDerivAt
  have hFDeriv (w : X) : (fderiv ℝ F (b, H b)) (0, w) = (fderiv ℝ M (V b)) w.val := by
    rw [hFC.fderiv, ContinuousLinearMap.comp_apply, hC, map_zero, zero_add]
  have hFu : ∀ᶠ p in 𝓝 (b, H b), F p = 0 → p.2 = H p.1 := by
    have ht := C.continuous.tendsto' (b, H b) (V b) (hCH b hParam.self_of_nhds)
    filter_upwards [ht.eventually hUnique] with p hp hpz
    have hpV : C (p.1, p.2) = V p.1 := by simpa only [hπC] using hp hpz
    apply Subtype.ext
    change p.2.val = (R (V p.1)).val
    rw [hR, ← hpV, hπC, hC]
    abel
  have hFcomm : ∀ᶠ p in 𝓝 (b, H' b), j (F' p) = F (p.1, e p.2) := by
    have ht := C'.continuous.tendsto' (b, H' b) (V' b) (hCH' b hParam'.self_of_nhds)
    filter_upwards [ht.eventually hcomm] with p hp
    change j (M' (C' (p.1, p.2))) = M (C (p.1, e p.2))
    rw [hp, hC', hC, map_add, hcommI, he]
  have hFL : Function.Bijective ((fderiv ℝ F (b, H b)).comp (ContinuousLinearMap.inr ℝ E X)) := by
    have heq : ((fderiv ℝ F (b, H b)).comp (ContinuousLinearMap.inr ℝ E X)) =
        (fderiv ℝ M (V b)).comp π.ker.subtypeL := by
      ext w
      exact hFDeriv w
    exact heq.symm ▸ hL
  have hFH : AnalyticAt ℝ H' b := by
    apply analyticAt_of_implicitGraph_of_solution_regular e j heinj hj F F' H H' b
      hH hFu hFcomm hFb hFC.differentiableAt hF' hFL
    intro w y hwy
    obtain ⟨w', hw'⟩ := hregular w y ((hFDeriv w).symm.trans hwy)
    have hp : π' w' = 0 := (hπ w').symm.trans (hw' ▸ w.property)
    exact ⟨⟨w', hp⟩, Subtype.ext hw'⟩
  have hHigh : AnalyticAt ℝ (fun a => C' (a, H' a)) b :=
    (C'.analyticAt (b, H' b)).comp (f := fun a : E => (a, H' a)) (x := b) (analyticAt_id.prod hFH)
  exact hHigh.congr (hParam'.mono fun a ha => hCH' a ha)

end

end Schauder.Analyticity
