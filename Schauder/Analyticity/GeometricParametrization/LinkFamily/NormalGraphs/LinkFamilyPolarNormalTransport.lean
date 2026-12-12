import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-! # The polar transport between nearby orthogonal projections -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric TauCeti
open scoped InnerProductSpace Topology

noncomputable section

/-- The two overlaps of complementary pairs of projections, on the ambient space. -/
def projectionOverlap {R : Type*} [Ring R] (P Q : R) : R :=
  Q * P + (1 - Q) * (1 - P)

/-- The ambient polar transport. On the first projected subspace this is the
polar factor of the second projection restricted to that subspace. -/
def projectionPolarTransport {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (P Q : R) : R :=
  projectionOverlap P Q * Ring.inverse (sqrtNearOne R (1 - (P - Q) ^ 2))

@[simp] theorem projectionPolarTransport_self {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] (P : R) (hP : IsIdempotentElem P) :
    projectionPolarTransport P P = 1 := by
  simp only [projectionPolarTransport, projectionOverlap, sub_self, zero_pow (by decide : 2 ≠ 0),
    sub_zero, sqrtNearOne_one, Ring.inverse_one, mul_one]
  rw [sub_mul, one_mul, mul_sub, mul_one, hP.eq]
  abel

/-- With the reference projection fixed, its transport is analytic at the
reference point in any real Banach algebra. This also applies to a Banach
algebra of Hölder fields of operators. -/
theorem analyticAt_projectionPolarTransport {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (P : R) :
    AnalyticAt ℝ (projectionPolarTransport P) P := by
  have hOne : AnalyticAt ℝ (fun _ : R => (1 : R)) P := analyticAt_const
  have hP : AnalyticAt ℝ (fun _ : R => P) P := analyticAt_const
  have hQ : AnalyticAt ℝ (fun Q : R => Q) P := analyticAt_id
  have hGram : AnalyticAt ℝ (fun Q : R => 1 - (P - Q) ^ 2) P :=
    hOne.sub ((hP.sub hQ).pow 2)
  have hRoot : AnalyticAt ℝ (fun Q : R => sqrtNearOne R (1 - (P - Q) ^ 2)) P :=
    (analyticAt_sqrtNearOne (A := R)).comp_of_eq hGram (by simp)
  have hInv : AnalyticAt ℝ (Ring.inverse : R → R) 1 :=
    analyticAt_inverse (𝕜 := ℝ) (1 : Rˣ)
  exact ((hQ.mul hP).add ((hOne.sub hQ).mul (hOne.sub hP))).mul
    (hInv.comp_of_eq hRoot (by simp))

private theorem sq_norm_lt_one {R : Type*} [NormedRing R] {a : R}
    (h : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [pow_two]
  have hmul := mul_le_mul_of_nonneg_left h.le (norm_nonneg a)
  exact (norm_mul_le _ _).trans_lt ((by simpa only [mul_one] using hmul :
    ‖a‖ * ‖a‖ ≤ ‖a‖).trans_lt h)

/-- The ambient transport is jointly analytic in the two operators wherever
their distance in the real Banach algebra is less than one. -/
theorem analyticAt_projectionPolarTransport_pair {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {z : R × R}
    (hgap : ‖z.1 - z.2‖ < 1) :
    AnalyticAt ℝ (fun w : R × R => projectionPolarTransport w.1 w.2) z := by
  let G (w : R × R) := 1 - (w.1 - w.2)^2
  let r (w : R × R) := sqrtNearOne R (G w)
  have hgap' := sq_norm_lt_one hgap
  have hNear : ‖G z - 1‖ < 1 := by
    change ‖1 - (z.1 - z.2) ^ 2 - 1‖ < 1
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hgap'
  have hu : IsUnit (r z) := isUnit_mul_self_iff.mp
    ((mul_self_sqrtNearOne hNear).symm ▸ (isUnit_one_sub_of_norm_lt_one hgap' : IsUnit (G z)))
  obtain ⟨u, hu⟩ := hu
  have hOne : AnalyticAt ℝ (fun _ : R × R => (1 : R)) z := analyticAt_const
  have hP : AnalyticAt ℝ (fun w : R × R => w.1) z := analyticAt_fst
  have hQ : AnalyticAt ℝ (fun w : R × R => w.2) z := analyticAt_snd
  have hG : AnalyticAt ℝ G z := hOne.sub ((hP.sub hQ).pow 2)
  have hR : AnalyticAt ℝ r z := (analyticOnNhd_sqrtNearOne (A := R) (G z)
    (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))).comp hG
  have hinv : AnalyticAt ℝ (Ring.inverse : R → R) (r z) := by
    rw [← hu]
    exact analyticAt_inverse (𝕜 := ℝ) u
  exact ((hQ.mul hP).add ((hOne.sub hQ).mul (hOne.sub hP))).mul (hinv.comp hR)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem star_projectionOverlap_mul (P Q : H →L[ℝ] H)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    star (projectionOverlap P Q) * projectionOverlap P Q = 1 - (P - Q) ^ 2 := by
  have hp := hP.isIdempotentElem.eq
  have hq := hQ.isIdempotentElem.eq
  have hp' : (1 - P) * (1 - P) = 1 - P := by
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hp]; abel
  have hq' : (1 - Q) * (1 - Q) = 1 - Q := by
    calc
      _ = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = _ := by rw [hq]; abel
  have hq₁ : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have hq₂ : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  simp only [projectionOverlap, star_add, star_mul, star_sub, star_one,
    hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
  calc
    _ = P * (Q * Q) * P + P * (Q * (1 - Q)) * (1 - P) +
        (1 - P) * ((1 - Q) * Q) * P +
        (1 - P) * ((1 - Q) * (1 - Q)) * (1 - P) := by noncomm_ring
    _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
      simp only [hq, hq₁, hq₂, hq', mul_zero, zero_mul, add_zero]
    _ = P * Q * P + ((1 - P) * (1 - P) - (1 - P) * Q * (1 - P)) := by noncomm_ring
    _ = 1 - (P - Q) ^ 2 := by
      rw [hp']
      conv_rhs => rw [sq]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hp, hq]
      abel

omit [CompleteSpace H] in
private theorem projectionOverlap_mul_eq (P Q : H →L[ℝ] H)
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    projectionOverlap P Q * P = Q * projectionOverlap P Q := by
  have hp : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.eq, sub_self]
  have hq : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ.eq, sub_self]
  unfold projectionOverlap
  rw [add_mul, mul_add, mul_assoc Q P P, hP.eq,
    mul_assoc (1 - Q) _ P, hp, mul_zero, add_zero,
    ← mul_assoc Q Q P, hQ.eq, ← mul_assoc Q (1 - Q), hq, zero_mul, add_zero]

private theorem commute_projectionGram (P Q : H →L[ℝ] H)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Commute P (1 - (P - Q)^2) := by
  let T := projectionOverlap P Q
  have h := projectionOverlap_mul_eq P Q hP.isIdempotentElem hQ.isIdempotentElem
  change T * P = Q * T at h
  have ha : P * star T = star T * Q := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congrArg star h
  rw [← star_projectionOverlap_mul P Q hP hQ]
  change P * (star T * T) = (star T * T) * P
  rw [← mul_assoc, ha, mul_assoc, ← h, mul_assoc]

private theorem isSelfAdjoint_sqrtNearOne_end {G : H →L[ℝ] H} (hG : IsSelfAdjoint G)
    (h : ‖G - 1‖ < 1) : IsSelfAdjoint (sqrtNearOne (H →L[ℝ] H) G) := by
  let adj : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) := adjointRealCLM
  have hs : HasSum (fun n => Ring.choose (2⁻¹ : ℝ) n • (G - 1) ^ n)
      (sqrtNearOne (H →L[ℝ] H) G) := hasSum_sqrtNearOne h
  have ha (n : ℕ) : adj (Ring.choose (2⁻¹ : ℝ) n • (G - 1) ^ n) =
      Ring.choose (2⁻¹ : ℝ) n • (G - 1) ^ n := by
    change star (Ring.choose (2⁻¹ : ℝ) n • (G - 1) ^ n) = _
    rw [star_smul, star_trivial, star_pow, star_sub, star_one, hG.star_eq]
  exact ((by simpa only [Function.comp_def, ha] using hs.map adj adj.continuous :
    HasSum (fun n => Ring.choose (2⁻¹ : ℝ) n • (G - 1) ^ n)
      (adj (sqrtNearOne (H →L[ℝ] H) G))).unique hs)

private theorem commute_sqrtNearOne {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {P G : R} (h : Commute P G) :
    Commute P (sqrtNearOne R G) := by
  rw [sqrtNearOne_eq_tsum]
  exact Commute.tsum_right _ fun n => ((h.sub_right (Commute.one_right P)).pow_right n).smul_right _

/-- When the projection gap is less than one, the ambient transport is an
isometry and intertwines the two projections. -/
theorem projectionPolarTransport_isometry_and_intertwines (P Q : H →L[ℝ] H)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hgap : ‖P - Q‖ < 1) :
    Isometry (⇑(projectionPolarTransport P Q : H →L[ℝ] H)) ∧
      projectionPolarTransport P Q * P = Q * projectionPolarTransport P Q := by
  let T := projectionOverlap P Q
  let G := 1 - (P - Q) ^ 2
  let R := sqrtNearOne (H →L[ℝ] H) G
  let S := Ring.inverse R
  change Isometry (⇑(T * S : H →L[ℝ] H)) ∧ (T * S) * P = Q * (T * S)
  have hG : star T * T = G := star_projectionOverlap_mul P Q hP hQ
  have hgap' := sq_norm_lt_one hgap
  have hGnear : ‖G - 1‖ < 1 := by
    change ‖1 - (P - Q) ^ 2 - 1‖ < 1
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hgap'
  have hR : R * R = G := mul_self_sqrtNearOne hGnear
  have hRu : IsUnit R := isUnit_mul_self_iff.mp
    (hR.symm ▸ (isUnit_one_sub_of_norm_lt_one hgap' : IsUnit G))
  have hGsa : IsSelfAdjoint G := by
    rw [← hG]
    change star (star T * T) = star T * T
    rw [star_mul, star_star]
  have hRsa : IsSelfAdjoint R := isSelfAdjoint_sqrtNearOne_end hGsa hGnear
  have hSsa : IsSelfAdjoint S := hRsa.ringInverse
  have hSR : S * R = 1 := Ring.inverse_mul_cancel _ hRu
  have hRS : R * S = 1 := Ring.mul_inverse_cancel _ hRu
  have hPS : Commute P S := by
    have hc : Commute P R := commute_sqrtNearOne (commute_projectionGram P Q hP hQ)
    obtain ⟨u, hu⟩ := hRu
    have hu' : Commute P (u : H →L[ℝ] H) := hu.symm ▸ hc
    exact (by simpa only [S, ← hu, Ring.inverse_unit] using hu'.units_inv_right)
  have hunitary : star (T * S) * (T * S) = 1 := by
    rw [star_mul, hSsa.star_eq, ← mul_assoc _ T S, mul_assoc S (star T) T, hG,
      ← hR, ← mul_assoc S R R, hSR, one_mul, hRS]
  have hiso : Isometry (⇑(T * S : H →L[ℝ] H)) := (isometry_iff_adjoint_comp_self _).mpr hunitary
  refine ⟨hiso, ?_⟩
  rw [mul_assoc, ← hPS.eq, ← mul_assoc, projectionOverlap_mul_eq P Q hP.isIdempotentElem
    hQ.isIdempotentElem, mul_assoc]

variable [FiniteDimensional ℝ H]

/-- Restricting the ambient polar transport to the source subspace gives an
isometry onto the target subspace. The ambient values are the same transport
operator on every vector of the source subspace. -/
theorem exists_projectionPolarTransport_linearIsometryEquiv (K L : Submodule ℝ H)
    (hgap : ‖K.starProjection - L.starProjection‖ < 1) :
    ∃ U : K ≃ₗᵢ[ℝ] L, ∀ x : K,
      (U x).val = projectionPolarTransport K.starProjection L.starProjection x.val := by
  let T := projectionPolarTransport K.starProjection L.starProjection
  obtain ⟨hT, hcomm⟩ := projectionPolarTransport_isometry_and_intertwines
    K.starProjection L.starProjection isStarProjection_starProjection
    isStarProjection_starProjection hgap
  have hEq (x : H) : T (K.starProjection x) = L.starProjection (T x) :=
    congrArg (fun A : H →L[ℝ] H => A x) hcomm
  have hmap (x : K) : T x.val ∈ L := by
    apply Submodule.starProjection_eq_self_iff.mp
    rw [← hEq, Submodule.starProjection_eq_self_iff.mpr x.property]
  let F : K →ₗᵢ[ℝ] L :=
    ⟨(T.toLinearMap.comp K.subtype).codRestrict L hmap,
      fun x => (AddMonoidHomClass.isometry_iff_norm T).mp hT x.val⟩
  have hS : Function.Surjective T := LinearMap.surjective_of_injective
    (f := T.toLinearMap) hT.injective
  refine ⟨LinearIsometryEquiv.ofSurjective F ?_, fun _ => rfl⟩
  intro y
  obtain ⟨x, hx⟩ := hS y.val
  have hPx : K.starProjection x = x := by
    apply hT.injective
    rw [hEq, hx, Submodule.starProjection_eq_self_iff.mpr y.property]
  exact ⟨⟨x, Submodule.starProjection_eq_self_iff.mp hPx⟩, Subtype.ext hx⟩

end
section FiberCompression

open ContinuousLinearMap Filter Metric TauCeti
open scoped InnerProductSpace Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H]

private theorem intertwines_sqrtNearOne {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (ι : E →L[ℝ] F) {G : F →L[ℝ] F} {C : E →L[ℝ] E}
    (hG : ‖G - 1‖ < 1) (hC : ‖C - 1‖ < 1) (hι : G ∘L ι = ι ∘L C) :
    sqrtNearOne (F →L[ℝ] F) G ∘L ι = ι ∘L sqrtNearOne (E →L[ℝ] E) C := by
  let L : (F →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (compL ℝ E F F).flip ι
  let R : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F := compL ℝ E E F ι
  have hsub (x : E) : (G - 1) (ι x) = ι ((C - 1) x) := by
    have h := congrArg (fun T : E →L[ℝ] F => T x) hι
    change G (ι x) = ι (C x) at h
    simp only [sub_apply, one_apply_eq_self, map_sub, h]
  have hpow (n : ℕ) (x : E) : ((G - 1) ^ n) (ι x) = ι (((C - 1)^n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hsub]
  have hterm (n : ℕ) : L (Ring.choose (2⁻¹ : ℝ) n • (G - 1)^n) =
      R (Ring.choose (2⁻¹ : ℝ) n • (C - 1)^n) := by
    ext x
    change (Ring.choose (2⁻¹ : ℝ) n • (G - 1)^n) (ι x) =
      ι ((Ring.choose (2⁻¹ : ℝ) n • (C - 1)^n) x)
    simp only [smul_apply, map_smul, hpow]
  have hL := (hasSum_sqrtNearOne hG).map L L.continuous
  have hR := (hasSum_sqrtNearOne hC).map R R.continuous
  have hL' : HasSum (fun n => R (Ring.choose (2⁻¹ : ℝ) n • (C - 1)^n))
      (L (sqrtNearOne (F →L[ℝ] F) G)) := by
    simpa only [Function.comp_def, hterm] using hL
  exact hL'.unique hR

set_option maxHeartbeats 1000000 in
/-- The restriction of the ambient polar formula to the first subspace is
the projection-restriction formula with the inverse square root of its
own Gram operator. -/
theorem projectionPolarTransport_comp_subtypeL (K L : Submodule ℝ H)
    (hgap : ‖K.starProjection - L.starProjection‖ < 1) :
    let A := L.starProjection ∘L K.subtypeL
    projectionPolarTransport K.starProjection L.starProjection ∘L K.subtypeL =
      A ∘L Ring.inverse (sqrtNearOne (K →L[ℝ] K) (A.adjoint ∘L A)) := by
  intro A
  let P := K.starProjection
  let Q := L.starProjection
  let T := projectionOverlap P Q
  let G := 1 - (P - Q)^2
  let C := A.adjoint ∘L A
  let ι := K.subtypeL
  let rG := sqrtNearOne (H →L[ℝ] H) G
  let rC := sqrtNearOne (K →L[ℝ] K) C
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hT : T ∘L ι = A := by
    ext x
    have hx : P x.val = x.val := Submodule.starProjection_eq_self_iff.mpr x.property
    change (Q * P + (1 - Q) * (1 - P)) x.val = Q x.val
    simp only [add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hx, sub_self, map_zero, add_zero]
  have hG : star T * T = G := star_projectionOverlap_mul P Q hP hQ
  have hC : C = K.orthogonalProjectionOnto ∘L (G ∘L ι) := by
    rw [show C = A.adjoint ∘L A from rfl, ← hT, adjoint_comp, K.adjoint_subtypeL, comp_assoc,
      ← comp_assoc (adjoint T) T ι]
    change K.orthogonalProjectionOnto ∘L ((star T * T) ∘L ι) = _
    rw [hG]
  have hPG := (commute_projectionGram P Q hP hQ).eq
  have hι : G ∘L ι = ι ∘L C := by
    ext x
    rw [hC]
    have hx : P x.val = x.val := Submodule.starProjection_eq_self_iff.mpr x.property
    change G x.val = P (G x.val)
    have he : P (G x.val) = G x.val := by
      simpa only [mul_apply_eq_comp, hx] using congrArg (fun M : H →L[ℝ] H => M x.val) hPG
    exact he.symm
  have hΔ := sq_norm_lt_one hgap
  have hGnear : ‖G - 1‖ < 1 := by
    change ‖1 - (P - Q)^2 - 1‖ < 1
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hΔ
  have hsub (x : K) : (G - 1) x.val = ι ((C - 1) x) := by
    have hx := congrArg (fun M : K →L[ℝ] H => M x) hι
    change G x.val = ι (C x) at hx
    simp only [sub_apply, one_apply_eq_self, map_sub, hx]
    rfl
  have hCnorm : ‖C - 1‖ ≤ ‖G - 1‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖ι ((C - 1) x)‖ ≤ ‖G - 1‖ * ‖x.val‖
    rw [← hsub]
    exact (G - 1).le_opNorm x.val
  have hCnear : ‖C - 1‖ < 1 := hCnorm.trans_lt hGnear
  have hGunit : IsUnit rG := isUnit_mul_self_iff.mp
    ((mul_self_sqrtNearOne hGnear).symm ▸ (isUnit_one_sub_of_norm_lt_one hΔ : IsUnit G))
  have hCu : IsUnit C := by
    have h : ‖(1 : K →L[ℝ] K) - C‖ < 1 := (norm_sub_rev (1 : K →L[ℝ] K) C).trans_lt hCnear
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (R := K →L[ℝ] K) h)
  have hCsq : rC * rC = C := mul_self_sqrtNearOne (A := K →L[ℝ] K) hCnear
  have hCunit : IsUnit rC := isUnit_mul_self_iff.mp (hCsq.symm ▸ hCu)
  have hR := intertwines_sqrtNearOne ι hGnear hCnear hι
  have hInv (x : K) : Ring.inverse rG (ι x) = ι (Ring.inverse rC x) := by
    have hc : rC (Ring.inverse rC x) = x :=
      congrArg (fun M : K →L[ℝ] K => M x) (Ring.mul_inverse_cancel _ hCunit)
    have hg : Ring.inverse rG (rG (ι (Ring.inverse rC x))) = ι (Ring.inverse rC x) :=
      congrArg (fun M : H →L[ℝ] H => M (ι (Ring.inverse rC x)))
        (Ring.inverse_mul_cancel _ hGunit)
    have hs : rG (ι (Ring.inverse rC x)) = ι (rC (Ring.inverse rC x)) :=
      congrArg (fun M : K →L[ℝ] H => M (Ring.inverse rC x)) hR
    rw [hc] at hs
    rw [← hs]
    exact hg
  ext x
  change T (Ring.inverse rG (ι x)) = A (Ring.inverse rC x)
  rw [hInv]
  exact congrArg (fun M : K →L[ℝ] H => M (Ring.inverse rC x)) hT

end
end FiberCompression

end Schauder.Analyticity
