import Schauder.Geometry.Sphere.Sobolev.HmTangentRoughEnergy
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity
import Schauder.Geometry.Sphere.Jacobi.HmSmoothAngularTrace
import Schauder.Geometry.Sphere.Sobolev.HmTangentSectionJet

/-! The first-order tangent Sobolev inner product is the polarized rough energy. -/

namespace Schauder

open MeasureTheory
open scoped ContDiff InnerProductSpace

open private Schauder.hmValueChartEquiv
  from Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry
open private Schauder.sum_hmTangentFrameJet_two
  from Schauder.Geometry.Sphere.Jacobi.HmSmoothAngularTrace

noncomputable section

/-- Adding two smooth tangent fields gives a smooth tangent field. -/
private def addSmoothHmTangentSection {A : LinkAtlas 2 hmSphere}
    (u v : SmoothHmTangentSection A) : SmoothHmTangentSection A :=
  ⟨fun θ => u.val θ + v.val θ,
    fun θ => by simp only [inner_add_left, u.property.1, v.property.1, add_zero],
    fun i m => (u.property.2 i m).add (v.property.2 i m)⟩

private theorem smoothHmTangentSectionJet_add {A : LinkAtlas 2 hmSphere}
    (u v : SmoothHmTangentSection A) (s : ℕ) :
    smoothHmTangentSectionJet A s (addSmoothHmTangentSection u v) =
      smoothHmTangentSectionJet A s u + smoothHmTangentSectionJet A s v := by
  apply Subtype.ext
  ext t : 1
  apply Lp.ext
  let w := addSmoothHmTangentSection u v
  let x := (smoothHmTangentSectionJet A s u).val t
  let y := (smoothHmTangentSectionJet A s v).val t
  let z := (smoothHmTangentSectionJet A s w).val t
  change (∀ᵐ p ∂(volume : Measure (Vec 2)), z p = (x + y) p)
  filter_upwards [ae_smoothHmTangentSobolev A w.val w.property.1 w.property.2 t,
    ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 t,
    ae_smoothHmTangentSobolev A v.val v.property.1 v.property.2 t,
    Lp.coeFn_add x y] with p hz hx hy hadd
  change z p = hmWeightedJet A w.val t p at hz
  change x p = hmWeightedJet A u.val t p at hx
  change y p = hmWeightedJet A v.val t p at hy
  change (x + y) p = x p + y p at hadd
  rw [hz, hadd, hx, hy]
  simpa only [w, addSmoothHmTangentSection, one_smul] using
    hmWeightedJet_linear_combination A u.val v.val u.property.2 v.property.2 1 1 t p

private theorem continuous_hmSmoothTangentSection {A : LinkAtlas 2 hmSphere}
    (u : SmoothHmTangentSection A) : Continuous u.val := by
  obtain ⟨F, hF, hChart⟩ :=
    A.exists_continuous_hmTangentFrameJet u.val u.property.1 u.property.2 0 Fin.elim0
  convert hF using 1
  funext θ
  obtain ⟨i, hi⟩ := A.covers θ
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target hi
  have he : (A.param i) p = θ := (A.param i).right_inv hi
  rw [← he, hChart i p hp]
  simp only [hmTangentFrameJet, Fin.prod_univ_zero, one_smul, Fintype.sum_unique, hmChartJet]

private theorem hmTraceValue_apply_eq_of_rough_section
    (A : LinkAtlas 2 hmSphere) (T : ↥(hmTangentSobolevSubspace A 2) →L[ℝ] LinkJetL2 A 0)
    (hT : ∀ (u : ↥(hmTangentSobolevSubspace A 2)) (i : Fin A.count),
      ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (hmJetComponent A (s := 0) (T u) 0 (Nat.zero_le 0) i Fin.elim0) p =
          -(∑ a : Fin 3,
            (hmJetComponent A (s := 2) u.val 2 (by decide) i (fun _ => a)) p) -
            (hmJetComponent A (s := 2) u.val 0 (Nat.zero_le 2) i Fin.elim0) p)
    (u w : SmoothHmTangentSection A)
    (hChart : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      w.val (A.param i p) = u.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) u.val 2 (fun _ => a) p) :
    T (smoothHmTangentSectionJet A 2 u) + (2 : ℝ) • (smoothHmTangentSectionJet A 0 u).val =
      (smoothHmTangentSectionJet A 0 w).val := by
  let J := smoothHmTangentSectionJet A 2 u
  let U := (smoothHmTangentSectionJet A 0 u).val
  let W := (smoothHmTangentSectionJet A 0 w).val
  ext t : 1
  obtain ⟨i, rfl⟩ := (Schauder.hmValueChartEquiv A).surjective t
  let z : LinkJetIndex A 0 := ⟨0, i, Fin.elim0⟩
  let z₂ : LinkJetIndex A 2 := ⟨0, i, Fin.elim0⟩
  let d (a : Fin 3) : LinkJetIndex A 2 := ⟨⟨2, by decide⟩, i, fun _ => a⟩
  change (T J) z + (2 : ℝ) • U z = W z
  apply Lp.ext
  have hR := hT J i
  change (∀ᵐ p ∂(volume : Measure (Vec 2)),
    ((T J) z) p = -(∑ a : Fin 3, (J.val (d a)) p) - (J.val z₂) p) at hR
  have htop : ∀ᵐ p ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
      (J.val (d a)) p = hmWeightedJet A u.val (d a) p :=
    ae_all_iff.mpr fun a => ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 (d a)
  filter_upwards [hR, htop,
    ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 z₂,
    ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 z,
    ae_smoothHmTangentSobolev A w.val w.property.1 w.property.2 z,
    Lp.coeFn_add ((T J) z) ((2 : ℝ) • U z), Lp.coeFn_smul (2 : ℝ) (U z)]
    with p hR htop hz₂ hz hw hadd hsmul
  change (↑((T J) z + (2 : ℝ) • U z) : Vec 2 → Vec 3) p = _
  rw [hadd, Pi.add_apply, hR, hsmul, Pi.smul_apply, hz₂, hz, hw]
  simp only [htop]
  by_cases hp : p ∈ A.integrationCell i
  · let ρ := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
    have hzero (v : hmSphere → Vec 3) :
        hmWeightedJet A v z p = ρ • v (A.param i p) := by
      simp only [z, ρ, hmWeightedJet, Set.indicator_of_mem hp, hmChartJet, Fin.val_zero,
        Fin.prod_univ_zero, one_smul, Fintype.sum_unique]
    have hzero₂ : hmWeightedJet A u.val z₂ p = ρ • u.val (A.param i p) := hzero u.val
    have hd (a : Fin 3) : hmWeightedJet A u.val (d a) p =
        ρ • hmTangentFrameJet (A.param i) u.val 2 (fun _ => a) p := by
      simp only [d, ρ, hmWeightedJet, hmTangentFrameJet, Set.indicator_of_mem hp]
    simp only [hzero, hzero₂, hd, ← Finset.smul_sum, hChart i p hp.1, smul_sub]
    rw [two_smul]
    abel
  · simp only [z, z₂, d, hmWeightedJet, Set.indicator_of_notMem hp, Finset.sum_const_zero,
      smul_zero, neg_zero, sub_zero, add_zero]

set_option maxHeartbeats 850000 in
/-- The first-order Sobolev pairing equals the value pairing with the smooth
image under one minus the connection Laplacian. -/
theorem inner_smoothHmTangentSectionJet_one_eq_rough_pairing
    (A : LinkAtlas 2 hmSphere) (u v w : SmoothHmTangentSection A)
    (hChart : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      w.val (A.param i p) = v.val (A.param i p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) v.val 2 (fun _ => a) p) :
    ⟪(smoothHmTangentSectionJet A 1 u).val, (smoothHmTangentSectionJet A 1 v).val⟫_ℝ =
      ⟪(smoothHmTangentSectionJet A 0 u).val, (smoothHmTangentSectionJet A 0 w).val⟫_ℝ := by
  obtain ⟨T, hT, hSym⟩ := A.exists_hmSymmetricShiftedTraceValueCLM
  let L := (hmTangentSobolevSubspace A 0).subtypeL.comp (lowerHmTangentSobolevCLM A (Nat.zero_le 2))
  let S := T + (2 : ℝ) • L
  let J (s : ℕ) (x : SmoothHmTangentSection A) := smoothHmTangentSectionJet A s x
  have hL (x : SmoothHmTangentSection A) : L (J 2 x) = (J 0 x).val :=
    congrArg Subtype.val (lowerHmTangentSobolevCLM_smoothHmTangentSobolev
      A x.val x.property.1 x.property.2 (Nat.zero_le 2))
  have hSJ (x y : SmoothHmTangentSection A)
      (h : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
        y.val (A.param i p) = x.val (A.param i p) -
          ∑ a : Fin 3, hmTangentFrameJet (A.param i) x.val 2 (fun _ => a) p) :
      S (J 2 x) = (J 0 y).val := by
    change T (J 2 x) + (2 : ℝ) • L (J 2 x) = _
    rw [hL]
    exact hmTraceValue_apply_eq_of_rough_section A T hT x y h
  have hdiag (x : SmoothHmTangentSection A) :
      ‖(J 1 x).val‖ ^ 2 = ⟪(J 0 x).val, S (J 2 x)⟫_ℝ := by
    obtain ⟨F, htan, hsmooth, hF⟩ := A.exists_hmSmoothAngularTrace
      x.val x.property.1 x.property.2
    let y : SmoothHmTangentSection A :=
      ⟨fun θ => F θ + (2 : ℝ) • x.val θ,
        fun θ => by
          simp only [inner_add_left, htan, real_inner_smul_left, x.property.1, mul_zero, add_zero],
        fun i m => (hsmooth i m).add ((x.property.2 i m).const_smul 2)⟩
    have hy (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source) :
        y.val (A.param i p) = x.val (A.param i p) -
          ∑ a : Fin 3, hmTangentFrameJet (A.param i) x.val 2 (fun _ => a) p := by
      change F (A.param i p) + (2 : ℝ) • x.val (A.param i p) = _
      rw [hF i p hp, Schauder.sum_hmTangentFrameJet_two A x.val hp, two_smul]
      abel
    rw [hSJ x y hy]
    rw [inner_hmValueJet_eq_riemannianVolume A x.val y.val
      (continuous_hmSmoothTangentSection x) (continuous_hmSmoothTangentSection y)
      (J 0 x).val (J 0 y).val
      (ae_smoothHmTangentSobolev A x.val x.property.1 x.property.2)
      (ae_smoothHmTangentSobolev A y.val y.property.1 y.property.2)]
    rw [norm_sq_hmSmoothTangentJet A x.val (J 1 x).val
      (ae_smoothHmTangentSobolev A x.val x.property.1 x.property.2)]
    exact A.hmTangentSobolevNormSq_one_eq_rough_energy x.val y.val x.property.1 x.property.2 hy
  have hsymm : ⟪(J 0 u).val, S (J 2 v)⟫_ℝ = ⟪(J 0 v).val, S (J 2 u)⟫_ℝ := by
    have h := hSym (J 2 u) (J 2 v)
    change ⟪T (J 2 u), L (J 2 v)⟫_ℝ = ⟪L (J 2 u), T (J 2 v)⟫_ℝ at h
    change ⟪(J 0 u).val, T (J 2 v) + (2 : ℝ) • L (J 2 v)⟫_ℝ =
      ⟪(J 0 v).val, T (J 2 u) + (2 : ℝ) • L (J 2 u)⟫_ℝ
    rw [hL, hL] at h ⊢
    have heq : ⟪(J 0 v).val, T (J 2 u)⟫_ℝ = ⟪(J 0 u).val, T (J 2 v)⟫_ℝ :=
      (real_inner_comm (T (J 2 u)) (J 0 v).val).trans h
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      heq, real_inner_comm (J 0 v).val (J 0 u).val]
  have hadd (s : ℕ) : J s (addSmoothHmTangentSection u v) = J s u + J s v :=
    smoothHmTangentSectionJet_add u v s
  have h := hdiag (addSmoothHmTangentSection u v)
  rw [hadd, hadd, hadd, map_add] at h
  change ‖(J 1 u).val + (J 1 v).val‖ ^ 2 =
    ⟪(J 0 u).val + (J 0 v).val, S (J 2 u) + S (J 2 v)⟫_ℝ at h
  simp only [norm_add_sq_real, inner_add_left, inner_add_right] at h
  change ⟪(J 1 u).val, (J 1 v).val⟫_ℝ = ⟪(J 0 u).val, (J 0 w).val⟫_ℝ
  rw [← hSJ v w hChart]
  linarith only [h, hdiag u, hdiag v, hsymm]

end

end Schauder
