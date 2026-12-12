import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChart

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal

/-- Transport the radial column and all tangential columns from the signed
cylinder to the flat ball, preserving the Hölder and size bounds. -/
theorem degree_one_flux_one_chart {n d : ℕ} {K α : ℝ≥0}
    (q B₀ : Point n → Vec d) (B₁ : Fin n → Point n → Vec d) :
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    let D : Set (Point n) := doubledUnit n
    let O : Set (Vec (1 + n)) := Metric.ball 0 1
    (HolderOnWith K α B₀ D ∧ ∀ p ∈ D, ‖B₀ p‖ ≤ (K : ℝ)) →
    (∀ j, HolderOnWith K α (B₁ j) D ∧ ∀ p ∈ D, ‖B₁ j p‖ ≤ (K : ℝ)) →
    (∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ p in D, ψ p • q p) =
        -(∫ p in D, fderiv ℝ ψ p (radialDir n) • B₀ p +
          ∑ j : Fin n, fderiv ℝ ψ p (tangentDir j) • B₁ j p)) →
    ∃ C : Fin (1 + n) → Vec (1 + n) → Vec d,
      (∀ j, HolderOnWith K α (C j) O ∧ ∀ x ∈ O, ‖C j x‖ ≤ (K : ℝ)) ∧
      ∀ φ : Vec (1 + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∫ x in O, φ x • q (A x)) =
          -(∫ x in O, ∑ j : Fin (1 + n), fderiv ℝ φ x (EuclideanSpace.single j 1) • C j x) := by
  intro L P A D O h₀ h₁ hWeak
  obtain ⟨hvol, hA, _, hMaps, hRad, hTan⟩ := degree_one_flatChart_properties n
  change MeasurePreserving A at hvol
  change MapsTo A O D at hMaps
  have hLip : LipschitzWith 1 A := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h : dist (A x) (A y) = ‖A (x - y)‖ := by rw [dist_eq_norm, map_sub]
    rw [h, dist_eq_norm, NNReal.coe_one, one_mul, hA, Prod.norm_def]
    apply max_le
    · exact (PiLp.norm_apply_le _ 0).trans (finAddEquivProd_norm_le 1 n (x - y)).1
    · exact (finAddEquivProd_norm_le 1 n (x - y)).2
  let C : Fin (1 + n) → Vec (1 + n) → Vec d :=
    Fin.addCases (fun _ x => B₀ (A x)) (fun j x => B₁ j (A x))
  have hpull {b : Point n → Vec d} (h : HolderOnWith K α b D ∧ ∀ p ∈ D, ‖b p‖ ≤ (K : ℝ)) :
      HolderOnWith K α (b ∘ A) O ∧ ∀ x ∈ O, ‖b (A x)‖ ≤ (K : ℝ) := by
    refine ⟨?_, fun x hx => h.2 _ (hMaps hx)⟩
    intro x hx y hy
    apply h.1.edist_le_of_le (hMaps hx) (hMaps hy)
    simpa only [ENNReal.coe_one, one_mul] using hLip.edist_le_mul x y
  refine ⟨C, ?_, ?_⟩
  · intro j
    refine Fin.addCases (motive := fun j =>
      HolderOnWith K α (C j) O ∧ ∀ x ∈ O, ‖C j x‖ ≤ (K : ℝ))
      (fun i => ?_) (fun i => ?_) j
    · simpa only [C, Fin.addCases_left, Function.comp_def] using hpull h₀
    · simpa only [C, Fin.addCases_right, Function.comp_def] using hpull (h₁ i)
  · intro φ hφ hφc hφO
    let ψ : Point n → ℝ := φ ∘ A.symm
    have hψ := hφ.comp A.symm.contDiff
    have hts : tsupport ψ ⊆ A.symm ⁻¹' tsupport φ := by
      apply closure_minimal _ (isClosed_closure.preimage A.symm.continuous)
      intro p hp
      exact subset_tsupport φ hp
    have hψc : HasCompactSupport ψ :=
      (hφc.image A.continuous).of_isClosed_subset isClosed_closure (fun p hp =>
        ⟨A.symm p, hts hp, A.apply_symm_apply p⟩)
    have hψD : tsupport ψ ⊆ D := by
      intro p hp
      simpa only [A.apply_symm_apply] using hMaps (hφO (hts hp))
    let u (p : Point n) := ψ p • q p
    let v (p : Point n) := fderiv ℝ ψ p (radialDir n) • B₀ p +
      ∑ j : Fin n, fderiv ℝ ψ p (tangentDir j) • B₁ j p
    let u' (x : Vec (1 + n)) := φ x • q (A x)
    let v' (x : Vec (1 + n)) := ∑ j : Fin (1 + n),
      fderiv ℝ φ x (EuclideanSpace.single j 1) • C j x
    have hu (x : Vec (1 + n)) : u (A x) = u' x := by
      simp only [u, u', ψ, Function.comp_apply, A.symm_apply_apply]
    have hv (x : Vec (1 + n)) : v (A x) = v' x := by
      have hF : HasFDerivAt φ (fderiv ℝ φ x) (A.symm (A x)) := by
        simpa only [A.symm_apply_apply] using (hφ.differentiable (by simp) x).hasFDerivAt
      have hδ : fderiv ℝ ψ (A x) = (fderiv ℝ φ x).comp A.symm.toContinuousLinearMap :=
        (hF.comp (A x) A.symm.toContinuousLinearMap.hasFDerivAt).fderiv
      have hR : A.symm.toContinuousLinearMap (radialDir n) =
          EuclideanSpace.single (Fin.castAdd n (0 : Fin 1)) 1 := by
        change A.symm (radialDir n) = _
        rw [← hRad, A.symm_apply_apply]
      have hT (j : Fin n) : A.symm.toContinuousLinearMap (tangentDir j) =
          EuclideanSpace.single (Fin.natAdd 1 j) 1 := by
        change A.symm (tangentDir j) = _
        rw [← hTan j, A.symm_apply_apply]
      simp only [v, v', hδ, ContinuousLinearMap.comp_apply, Fin.sum_univ_add,
        Fin.sum_univ_one, C, Fin.addCases_left, Fin.addCases_right, hR, hT]
    have hAll : (∫ p, u p) = -(∫ p, v p) := by
      have hw : (∫ p in D, u p) = -(∫ p in D, v p) := hWeak ψ hψ hψc hψD
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := u),
        setIntegral_eq_integral_of_forall_compl_eq_zero (f := v)] at hw
      · exact hw
      · intro p hp
        have hz := fderiv_of_notMem_tsupport ℝ (fun hs => hp (hψD hs))
        simp only [v, hz, zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      · intro p hp
        have hz : ψ p = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hp (hψD hs))
        simp only [u, hz, zero_smul]
    have hEmb : MeasurableEmbedding A := A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hvol.integral_comp hEmb u, ← hvol.integral_comp hEmb v] at hAll
    simp only [hu, hv] at hAll
    change (∫ x in O, u' x) = -(∫ x in O, v' x)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := u'),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := v')]
    · exact hAll
    · intro x hx
      have hz := fderiv_of_notMem_tsupport ℝ (fun hs => hx (hφO hs))
      simp only [v', hz, zero_apply, zero_smul, Finset.sum_const_zero]
    · intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hφO hs))
      simp only [u', hz, zero_smul]

end Schauder
