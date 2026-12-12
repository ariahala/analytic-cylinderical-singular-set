import Schauder.Geometry.Sphere.Spectral.HmAngularGraphCoefficients
import Schauder.Geometry.Sphere.Jacobi.HmSmoothAngularTrace
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity

/-! The completed angular trace takes values in the genuine high order-zero
sphere Sobolev space. -/

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

open private Schauder.hm_rotatedGradient_weighted_zero_on_cell
  Schauder.hm_rotatedGradient_lower_rep
  from Schauder.Geometry.Sphere.Spectral.HmHighRotatedGradientEigenjetRealization
open private Schauder.hmEigen_value_ext from Schauder.Geometry.Sphere.Spectral.HmNonzeroEigenjetHigh

/-- The shifted angular trace is a bounded map from the completed high
order-two space to the completed high value space. -/
theorem LinkAtlas.exists_hmHighAngularValueCLM (P : LinkAtlas 2 hmSphere) :
    ∃ T : HmSobolev P 2 →L[ℝ] HmSobolev P 0,
      (∀ u v, has_hm_angular_image P (s := 0) u v ↔ T u = v) ∧
      ∀ u w, ⟪(T u).val, hmLowerJet P (Nat.zero_le 2) w.val⟫_ℝ =
        ⟪hmLowerJet P (Nat.zero_le 2) u.val, (T w).val⟫_ℝ := by
  classical
  obtain ⟨A, hA, hSymm⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let D := hmTangentSobolevSubspace P 2
  let V := hmTangentSobolevSubspace P 0
  let G := hmSmoothTangentJets P 2
  have hG : (↑(Submodule.span ℝ G) : Set (LinkJetL2 P 2)) = G := span_hmSmoothTangentJets_eq P 2
  have hclosedD : IsClosed (D : Set (LinkJetL2 P 2)) := isClosed_closure
  have hclosedV : IsClosed (V : Set (LinkJetL2 P 0)) := isClosed_closure
  have hCore (x : D) (hx : x.val ∈ G) : A x ∈ V := by
    obtain ⟨u, htan, hsmooth, hrep⟩ := hx
    obtain ⟨v, hvt, hvs, hvc⟩ := P.exists_hmSmoothAngularTrace u htan hsmooth
    let y := smoothHmTangentSobolev P v hvt hvs 0
    suffices A x = y.val by
      rw [this]
      exact y.property
    apply Schauder.hmEigen_value_ext P
    intro i
    let i₀ : LinkJetIndex P 0 := ⟨0, i, Fin.elim0⟩
    have hx₀ : ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (hmJetComponent P x.val 0 (Nat.zero_le 2) i Fin.elim0) p =
          hmWeightedJet P (s := 2) u ⟨0, i, Fin.elim0⟩ p := hrep ⟨0, i, Fin.elim0⟩
    have hx₂ : ∀ᵐ p ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        (hmJetComponent P x.val 2 le_rfl i (fun _ => a)) p =
          hmWeightedJet P (s := 2) u ⟨2, i, fun _ => a⟩ p :=
      ae_all_iff.mpr fun a => hrep ⟨2, i, fun _ => a⟩
    filter_upwards [hA x i, hx₀, hx₂, ae_smoothHmTangentSobolev P v hvt hvs i₀]
      with p hpA hp₀ hp₂ hpy
    change (A x i₀) p = _
    change (A x i₀) p = _ at hpA
    rw [hpA, hpy, hp₀, Finset.sum_congr rfl (fun a _ => hp₂ a)]
    change -(∑ a : Fin 3, hmWeightedJet P (s := 2) u
      ⟨⟨2, Nat.lt_succ_of_le (le_refl 2)⟩, i, fun _ => a⟩ p) -
        hmWeightedJet P (s := 2) u ⟨0, i, Fin.elim0⟩ p =
      hmWeightedJet P (s := 0) v ⟨0, i, Fin.elim0⟩ p
    by_cases hp : p ∈ P.integrationCell i
    · rw [P.sum_hmWeightedJet_two (s := 2) le_rfl u hp,
        Schauder.hm_rotatedGradient_weighted_zero_on_cell P u i p hp,
        Schauder.hm_rotatedGradient_weighted_zero_on_cell P v i p hp, hvc i p hp.1]
      rw [smul_sub, smul_neg]
    · simp only [hmWeightedJet, Set.indicator_of_notMem hp, Finset.sum_const_zero, neg_zero, sub_zero]
  have hTangent (x : D) : A x ∈ V := by
    let core : Set D := {u | u.val ∈ G}
    have hImage : (Subtype.val : D → LinkJetL2 P 2) '' core = G := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hz
        have hzD : z ∈ D := Submodule.le_topologicalClosure _ (Submodule.subset_span hz)
        exact ⟨⟨z, hzD⟩, hz, rfl⟩
    have hx : x ∈ closure core := by
      rw [hclosedD.isClosedEmbedding_subtypeVal.isEmbedding.closure_eq_preimage_closure_image core]
      change x.val ∈ closure ((Subtype.val : D → LinkJetL2 P 2) '' core)
      rw [hImage, ← hG]
      exact x.property
    exact closure_minimal (fun _ hu => hCore _ hu) (hclosedV.preimage A.continuous) hx
  have hOrth (x : D) : A x ∈ (Submodule.span ℝ (hmLowJets P))ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro w hw
    let pairing : LinkJetL2 P 0 →ₗ[ℝ] ℝ := (innerSL ℝ (A x)).toLinearMap
    change pairing w = 0
    suffices Submodule.span ℝ (hmLowJets P) ≤ LinearMap.ker pairing from this hw
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨U, hmode, hrep⟩ := hz
    have hLift : ∃ u : D, ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (u.val t) p = hmWeightedJet P U t p := by
      rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨u, hu, hrepr⟩ := P.exists_hmTranslation_tangentSobolev_two c
        exact ⟨⟨u, hu⟩, hrepr⟩
      · exact P.exists_hmRotation_tangentSobolev_two c
    obtain ⟨u, hu⟩ := hLift
    have hValue : hmLowerJet P (Nat.zero_le 2) u.val = z := by
      apply Schauder.hmEigen_value_ext P
      intro i
      let t : LinkJetIndex P 0 := ⟨0, i, Fin.elim0⟩
      filter_upwards [Schauder.hm_rotatedGradient_lower_rep P u.val U hu t, hrep t] with p hp hq
      exact hp.trans hq.symm
    have hKernel := ae_hm_shifted_trace_eq_zero_of_represented_low_mode P U u.val hmode hu
    have hZero : A u = 0 := by
      apply Schauder.hmEigen_value_ext P
      intro i
      filter_upwards [hA u i, hKernel i,
        Lp.coeFn_zero (E := Vec 3) (p := 2) (μ := (volume : Measure (Vec 2)))]
        with p hp hker hz₀
      exact (hp.trans hker).trans hz₀.symm
    change ⟪A x, z⟫_ℝ = 0
    rw [← hValue, hSymm x u, hZero, inner_zero_right]
  let incl : HmSobolev P 2 →L[ℝ] D :=
    (hmHighSobolevSubspace P 2).subtypeL.codRestrict D fun u => u.property.1
  have hLowZero (z : LinkJetL2 P 0) : hmLowerJet P (Nat.zero_le 0) z = z := by
    apply PiLp.ext
    rintro ⟨j, i, a⟩
    rfl
  let T : HmSobolev P 2 →L[ℝ] HmSobolev P 0 := (A.comp incl).codRestrict
    (hmHighSobolevSubspace P 0) fun u => ⟨hTangent (incl u), by
      change hmLowerJet P (Nat.zero_le 0) (A (incl u)) ∈ _
      rw [hLowZero]
      exact hOrth (incl u)⟩
  refine ⟨T, ?_, ?_⟩
  · intro u v
    rw [has_hm_angular_image_zero_iff_trace_eq P A hA]
    change (T u).val = v.val ↔ T u = v
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · intro u w
    exact hSymm (incl u) (incl w)

end Schauder
