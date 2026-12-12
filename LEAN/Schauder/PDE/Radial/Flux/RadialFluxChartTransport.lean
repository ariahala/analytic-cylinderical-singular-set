import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- A weak divergence identity in radial and tangential product coordinates
pulls back to the flat Euclidean unit ball. -/
theorem radialFlux_weak_divergence_flat_of_product {k n d : ℕ}
    (q : Vec k × Vec n → Vec d) (A : Fin k → Vec k × Vec n → Vec d) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let D : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let C : Fin (k + n) → Vec (k + n) → Vec d :=
      Fin.addCases (fun i x => A i (L x)) (fun _ _ => 0)
    (∀ ψ : Vec k × Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ D →
      (∫ p in D, ψ p • q p) =
        -(∫ p in D, ∑ i : Fin k,
          fderiv ℝ ψ p (EuclideanSpace.single i 1, 0) • A i p)) →
    ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, φ x • q (L x)) =
        -(∫ x in B, ∑ i : Fin (k + n),
          fderiv ℝ φ x (EuclideanSpace.single i 1) • C i x) := by
  intro L D B C hweak φ hφ hφc hφB
  haveI : ContinuousSMul ℝ (Vec k × Vec n) := Prod.continuousSMul
  let ψ : Vec k × Vec n → ℝ := φ ∘ L.symm
  have hψ := hφ.comp L.symm.contDiff
  have hts : tsupport ψ ⊆ L.symm ⁻¹' tsupport φ := by
    apply closure_minimal _ (isClosed_closure.preimage L.symm.continuous)
    intro p hp
    exact subset_tsupport φ hp
  have hψc : HasCompactSupport ψ :=
    (hφc.image L.continuous).of_isClosed_subset isClosed_closure (fun p hp =>
      ⟨L.symm p, hts hp, L.apply_symm_apply p⟩)
  have hBD : ∀ x ∈ B, L x ∈ D := by
    intro x hx
    have hxnorm : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    have hsq := (finAddEquivProd_volume_and_norm k n).2 x
    have hrad : ‖(L x).1‖ ≤ ‖x‖ :=
      le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
    have htan : ‖(L x).2‖ ≤ ‖x‖ :=
      le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
    simpa only [D, mem_prod, Metric.mem_ball, dist_zero_right] using
      And.intro (hrad.trans_lt hxnorm) (htan.trans_lt hxnorm)
  have hψD : tsupport ψ ⊆ D := by
    intro p hp
    simpa only [L.apply_symm_apply] using hBD (L.symm p) (hφB (hts hp))
  let f (p : Vec k × Vec n) : Vec d := ψ p • q p
  let g (p : Vec k × Vec n) : Vec d :=
    ∑ i : Fin k, fderiv ℝ ψ p (EuclideanSpace.single i 1, 0) • A i p
  let f' (x : Vec (k + n)) : Vec d := φ x • q (L x)
  let g' (x : Vec (k + n)) : Vec d :=
    ∑ i : Fin (k + n), fderiv ℝ φ x (EuclideanSpace.single i 1) • C i x
  have hf_comp : ∀ x, f (L x) = f' x := by
    intro x
    simp only [f, f', ψ, Function.comp_apply, L.symm_apply_apply]
  have hg_comp : ∀ x, g (L x) = g' x := by
    intro x
    have hδ : fderiv ℝ ψ (L x) =
        (fderiv ℝ φ x).comp L.symm.toContinuousLinearMap := by
      have hδφ : HasFDerivAt φ (fderiv ℝ φ x) (L.symm (L x)) := by
        rw [L.symm_apply_apply]
        exact (hφ.differentiable (by simp) x).hasFDerivAt
      have hδL : HasFDerivAt (L.symm : Vec k × Vec n → Vec (k + n))
          L.symm.toContinuousLinearMap (L x) := L.symm.toContinuousLinearMap.hasFDerivAt
      exact (hδφ.comp (L x) hδL).fderiv
    dsimp only [g, g']
    rw [hδ, Fin.sum_univ_add]
    simp only [C, Fin.addCases_left, Fin.addCases_right, smul_zero, Finset.sum_const_zero, add_zero,
      ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← finAddEquivProd_single_castAdd (n := n) i (1 : ℝ)]
    change fderiv ℝ φ x (L.symm (L (EuclideanSpace.single (Fin.castAdd n i) 1))) • A i (L x) = _
    rw [L.symm_apply_apply]
  have hwhole : (∫ p, f p) = -(∫ p, g p) := by
    have hw := hweak ψ hψ hψc hψD
    change (∫ p in D, f p) = -(∫ p in D, g p) at hw
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := f),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := g)] at hw
    · exact hw
    · intro p hp
      have hzero := fderiv_of_notMem_tsupport ℝ (fun hs => hp (hψD hs))
      simp only [g, hzero, zero_apply, zero_smul, Finset.sum_const_zero]
    · intro p hp
      have hzero : ψ p = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hp (hψD hs))
      simp only [f, hzero, zero_smul]
  have hmap : MeasurePreserving L := (finAddEquivProd_volume_and_norm k n).1
  have hEmb : MeasurableEmbedding L := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hmap.integral_comp hEmb f, ← hmap.integral_comp hEmb g] at hwhole
  simp only [hf_comp, hg_comp] at hwhole
  change (∫ x in B, f' x) = -(∫ x in B, g' x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := f'),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := g')]
  · exact hwhole
  · intro x hx
    have hzero := fderiv_of_notMem_tsupport ℝ (fun hs => hx (hφB hs))
    simp only [g', hzero, zero_apply, zero_smul, Finset.sum_const_zero]
  · intro x hx
    have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hφB hs))
    simp only [f', hzero, zero_smul]

end Schauder
