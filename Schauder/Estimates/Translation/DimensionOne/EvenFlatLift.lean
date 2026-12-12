import Schauder.Estimates.Translation.DimensionOne.EvenWeakPoisson

/-! Cartesian form of the even weak translation lift. -/

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal

private theorem even_lift_integrable_data {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (M K : ℝ≥0) (z f : Point n → Vec d)
    (hz : ContinuousOn z (cylinder n 1)) (hf : ContinuousOn f (cylinder n 1))
    (hM : ∀ p ∈ cylinder n 1, ‖z p‖ ≤ (M : ℝ))
    (hK : ∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) :
    let D : Set (Point n) := doubledUnit n
    let U (p : Point n) := z (|p.1|, p.2)
    let F (p : Point n) := |p.1|⁻¹ • f (|p.1|, p.2)
    IntegrableOn U D ∧ IntegrableOn F D ∧
      (∀ᵐ p ∂volume.restrict D, ‖U p‖ ≤ (M : ℝ)) := by
  intro D U F
  have hMz : ∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ) := by
    intro p hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.1.2.le).trans (hM p hp)
  obtain ⟨hW, hOdd, _⟩ := degree_one_height_one_integrable_data hα hα₁ M K z f hz hf hMz hK
  have hD : MeasurableSet D := (doubledUnit n).isOpen.measurableSet
  have hAe := ae_restrict_of_ae (ae_radial_ne_zero (n := n)) (s := D)
  have hUm : AEStronglyMeasurable U (volume.restrict D) := by
    refine (measurable_fst.inv.aestronglyMeasurable.smul hW.aestronglyMeasurable).congr ?_
    filter_upwards [hAe] with p hp
    change p.1⁻¹ • (p.1 • z (|p.1|, p.2)) = z (|p.1|, p.2)
    rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
  have hUs : ∀ᵐ p ∂volume.restrict D, ‖U p‖ ≤ (M : ℝ) := by
    filter_upwards [hAe, ae_restrict_mem hD] with p hp hpD
    exact hM _ ⟨⟨abs_pos.mpr hp, abs_lt.mpr hpD.1⟩, hpD.2⟩
  let C : Set (Point n) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDC : D ⊆ C := fun _ hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, Metric.ball_subset_closedBall hp.2⟩
  have hvol : volume D < ⊤ := (measure_mono hDC).trans_lt hC.measure_lt_top
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hvol⟩
  refine ⟨(integrable_const (M : ℝ)).mono' hUm hUs, ?_, hUs⟩
  let s (p : Point n) := p.1 / |p.1|
  have hs : Measurable s := measurable_fst.div measurable_fst.abs
  have hb (p : Point n) : ‖s p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, show s p = p.1 / |p.1| from rfl, abs_div, abs_abs]
    exact div_self_le_one _
  refine (hOdd.bdd_smul 1 hs.aestronglyMeasurable (Eventually.of_forall hb)).congr ?_
  filter_upwards [hAe] with p hp
  change s p • (p.1⁻¹ • f _) = _
  rw [smul_smul]
  congr 1
  change p.1 / |p.1| * p.1⁻¹ = |p.1|⁻¹
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp, one_mul]

/-- With zero-trace decay, the even Cartesian lift is bounded and has an
integrable weak Poisson source across the spine. -/
theorem translation_one_flat_weakPoisson {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (M K : ℝ≥0) (z f : Point n → Vec d)
    (hz : ContinuousOn z (cylinder n 1)) (hf : ContinuousOn f (cylinder n 1))
    (hM : ∀ p ∈ cylinder n 1, ‖z p‖ ≤ (M : ℝ))
    (hK : ∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ))
    (hw : translation_weak 1 z f) :
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (1 + n)) := Metric.ball 0 1
    let u (x : Vec (1 + n)) := z (‖(L x).1‖, (L x).2)
    let F (x : Vec (1 + n)) := ‖(L x).1‖⁻¹ • f (‖(L x).1‖, (L x).2)
    AEStronglyMeasurable u (volume.restrict B) ∧
    (∀ᵐ x ∂volume.restrict B, ‖u x‖ ≤ (M : ℝ)) ∧
    IntegrableOn F B ∧
    ∀ φ : Vec (1 + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • F x := by
  intro L B u F
  let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let A : Vec (1 + n) ≃L[ℝ] Point n :=
    L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  let D : Set (Point n) := doubledUnit n
  let U (p : Point n) := z (|p.1|, p.2)
  let H (p : Point n) := |p.1|⁻¹ • f (|p.1|, p.2)
  let C : Set (Vec (1 + n)) := A ⁻¹' D
  obtain ⟨hU, hH, hUs⟩ := even_lift_integrable_data hα hα₁ M K z f hz hf hM hK
  obtain ⟨hAvol, hA, hNorm, hAB, _, _⟩ := degree_one_flatChart_properties n
  change MeasurePreserving A at hAvol
  change MapsTo A B D at hAB
  have hAemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have hD : MeasurableSet D := (doubledUnit n).isOpen.measurableSet
  have hAC := hAvol.restrict_preimage hD
  have hC : MeasurableSet C := hD.preimage A.continuous.measurable
  have hUA (x : Vec (1 + n)) : U (A x) = u x := by
    change z (|(A x).1|, (A x).2) = z (‖(L x).1‖, (L x).2)
    rw [hNorm, congrArg Prod.snd (hA x)]
  have hHA (x : Vec (1 + n)) : H (A x) = F x := by
    change |(A x).1|⁻¹ • f (|(A x).1|, (A x).2) = ‖(L x).1‖⁻¹ • f (‖(L x).1‖, (L x).2)
    rw [hNorm, congrArg Prod.snd (hA x)]
  have hu : IntegrableOn u B := by
    have ht := hAC.integrable_comp_of_integrable hU
    exact IntegrableOn.mono_set (ht.congr (Eventually.of_forall hUA)) hAB
  have hF : IntegrableOn F B := by
    have ht := hAC.integrable_comp_of_integrable hH
    exact IntegrableOn.mono_set (ht.congr (Eventually.of_forall hHA)) hAB
  have huM : ∀ᵐ x ∂volume.restrict B, ‖u x‖ ≤ (M : ℝ) := by
    have ht := hAC.quasiMeasurePreserving.ae hUs
    refine (ae_restrict_of_ae_restrict_of_subset hAB ht).mono fun x hx => ?_
    change ‖U (A x)‖ ≤ (M : ℝ) at hx
    rwa [hUA] at hx
  refine ⟨hu.aestronglyMeasurable, huM, hF, ?_⟩
  intro φ hφ hc hφB
  let ψ : Point n → ℝ := φ ∘ A.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp A.symm.toContinuousLinearMap.contDiff
  have hψsupp : tsupport ψ = A '' tsupport φ := by
    rw [show tsupport ψ = A.symm ⁻¹' tsupport φ from
      tsupport_comp_eq_preimage φ A.symm.toHomeomorph]
    ext p
    constructor
    · intro hp
      exact ⟨A.symm p, hp, A.apply_symm_apply p⟩
    · rintro ⟨X, hX, rfl⟩
      change A.symm (A X) ∈ tsupport φ
      rwa [A.symm_apply_apply]
  have hψk : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hψsupp]
    exact hc.image A.continuous
  have hψD : tsupport ψ ⊆ D := by
    rw [hψsupp]
    rintro _ ⟨x, hx, rfl⟩
    exact hAB (hφB hx)
  let Ψ : TestFunction (doubledUnit n) ℝ ⊤ := ⟨ψ, hψ, hψk, hψD⟩
  have hweak := translation_one_even_weakPoisson_on_doubledUnit hw hU hH Ψ
  change (∫ p in D, translationOp 1 ψ p • U p) = ∫ p in D, ψ p • H p at hweak
  let G (x : Vec (1 + n)) : Vec d :=
    (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x
  let J (x : Vec (1 + n)) := φ x • F x
  have hGL (x : Vec (1 + n)) : G x = translationOp 1 ψ (A x) • U (A x) := by
    change (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x =
      translationOp 1 ψ (A x) • U (A x)
    rw [hUA]
    exact congrArg (fun a : ℝ => a • u x) (degree_one_flatChart_laplacian φ hφ x)
  have hJR (x : Vec (1 + n)) : J x = ψ (A x) • H (A x) := by
    change φ x • F x = φ (A.symm (A x)) • H (A x)
    rw [hHA, A.symm_apply_apply]
  have hrestrict (w : Vec (1 + n) → Vec d) (hw : ∀ x ∈ C \ B, w x = 0) :
      (∫ x in B, w x) = ∫ x in C, w x :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC hAB hw).symm
  have hG0 (x : Vec (1 + n)) (hx : x ∈ C \ B) : G x = 0 := by
    have h₀ : x ∉ tsupport (fderiv ℝ φ) :=
      fun h => hx.2 (hφB (tsupport_fderiv_subset ℝ h))
    simp only [G, fderiv_of_notMem_tsupport ℝ h₀, zero_apply,
      Finset.sum_const_zero, zero_smul]
  have hJ0 (x : Vec (1 + n)) (hx : x ∈ C \ B) : J x = 0 := by
    simp only [J, image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hφB h)), zero_smul]
  change (∫ x in B, G x) = ∫ x in B, J x
  rw [hrestrict G hG0, hrestrict J hJ0, setIntegral_congr_fun hC (fun x _ => hGL x),
    setIntegral_congr_fun hC (fun x _ => hJR x)]
  rw [hAvol.setIntegral_preimage_emb hAemb (s := D)
      (g := fun p => translationOp 1 ψ p • U p),
    hAvol.setIntegral_preimage_emb hAemb (s := D) (g := fun p => ψ p • H p)]
  exact hweak

end Schauder
