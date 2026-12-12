import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenHolderFromOverlap

/-! # The frozen center coefficient from the radial derivative -/

namespace Schauder.Analyticity

open Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {n d : ℕ} {E B : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem fderiv_frozenCenter_radial (a : Vec d) (L : Vec n →L[ℝ] Vec d)
    (p : Point n) :
    fderiv ℝ (fun q : Point n => L q.2 + q.1 • a) p ((1, 0) : Point n) = a := by
  let D : Point n →L[ℝ] Vec d :=
    L.comp (ContinuousLinearMap.snd ℝ ℝ (Vec n)) +
      (ContinuousLinearMap.fst ℝ ℝ (Vec n)).smulRight a
  change fderiv ℝ D p _ = _
  rw [D.fderiv]
  simp [D]

private theorem fderiv_physicalAnnularCenter {c : Point n} (hc : 0 < c.1)
    (a₀ : Vec d) {g : Point n → Vec d × B} {e : Point n}
    (hg : ContDiffAt ℝ ∞ g e) (w : Point n) :
    fderiv ℝ (Prod.fst ∘ physicalAnnularGauge c a₀ g)
      (spineRescale c.2 c.1 e) w = fderiv ℝ (Prod.fst ∘ g) e w := by
  let u := Prod.fst ∘ physicalAnnularGauge c a₀ g
  have hu : ContDiffAt ℝ 1 u (spineRescale c.2 c.1 e) := by
    have hcoord : ContDiff ℝ 1 (physicalAnnularCoordinates c) := by
      change ContDiff ℝ 1 (fun q => physicalAnnularCoordinates c q)
      simp only [physicalAnnularCoordinates_eq]
      exact (contDiff_const.mul contDiff_fst).prodMk
        ((contDiff_snd.sub contDiff_const).const_smul _)
    have hc' := hcoord.contDiffAt (x := spineRescale c.2 c.1 e)
    have hg' : ContDiffAt ℝ 1 (Prod.fst ∘ g) (physicalAnnularCoordinates c
        (spineRescale c.2 c.1 e)) := by
      rw [physicalAnnularCoordinates_spineRescale hc.ne']
      exact hg.fst.of_le (by simp)
    change ContDiffAt ℝ 1 (fun q => a₀ + c.1 •
      (Prod.fst ∘ g) (physicalAnnularCoordinates c q)) _
    exact contDiffAt_const.add ((hg'.comp _ hc').const_smul _)
  have heq : annularRescaledCenter c.2 c.1 a₀ u = Prod.fst ∘ g := by
    funext q
    simp only [annularRescaledCenter, u, Function.comp_apply,
      physicalAnnularGauge_spineRescale hc.ne', add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hD := annularRescaledCenter_weighted_iteratedFDeriv_succ c.2 hc.ne' a₀
    (j := 0) (a := u) (p := e) hu
  simp only [heq, pow_zero, one_smul] at hD
  change iteratedFDeriv ℝ 1 (Prod.fst ∘ g) e =
    iteratedFDeriv ℝ 1 u (spineRescale c.2 c.1 e) at hD
  have h := congrArg (fun t : Point n [×1]→L[ℝ] Vec d => t (fun _ => w)) hD
  simpa only [iteratedFDeriv_one_apply, u] using h.symm

private theorem frozenCenter_le_of_annularComparison
    {g : Point n → Vec d × B} {w : Point n → E} {χ : E} {b : B}
    {a : Vec d} {L : Vec n →L[ℝ] Vec d} {e : Point n} {M α : ℝ}
    (he : e ∈ ball ((1, 0) : Point n) (1/8))
    (hg : ContDiffAt ℝ ∞ g e)
    (h : WeightedNormalizedSliceBounds (fun p => (L p.2 + p.1 • a, b)) g
      (fun p => p.1 • χ) w α M) :
    ‖fderiv ℝ (Prod.fst ∘ g) e ((1, 0) : Point n) - a‖ ≤ M := by
  let F := Prod.fst ∘ g
  let ref := fun p : Point n => L p.2 + p.1 • a
  have hF : DifferentiableAt ℝ F e := hg.fst.differentiableAt (by simp)
  have hRef : DifferentiableAt ℝ ref e :=
    (L.differentiableAt.comp e differentiableAt_snd).add
      (differentiableAt_fst.smul_const a)
  have hnorm : ‖fderiv ℝ (fun p => F p - ref p) e‖ ≤ M := by
    simpa only [Nat.sub_self, pow_zero, one_smul, norm_iteratedFDeriv_one, F, ref, Function.comp_apply] using
      (h.2.2 1 le_rfl (by norm_num)).1 e he
  have hunit : ‖((1, 0) : Point n)‖ = 1 := by simp [Prod.norm_def]
  calc
    _ = ‖fderiv ℝ (fun p => F p - ref p) e ((1, 0) : Point n)‖ := by
      change ‖fderiv ℝ F e ((1, 0) : Point n) - a‖ =
        ‖fderiv ℝ (F - ref) e ((1, 0) : Point n)‖
      have hRad : fderiv ℝ ref e ((1, 0) : Point n) = a := fderiv_frozenCenter_radial a L e
      rw [fderiv_sub hF hRef, sub_apply, hRad]
    _ ≤ ‖fderiv ℝ (fun p => F p - ref p) e‖ * ‖((1, 0) : Point n)‖ :=
      (fderiv ℝ (fun p => F p - ref p) e).le_opNorm _
    _ ≤ M := by simpa only [hunit, mul_one] using hnorm

/-- Physical agreement on an open annular overlap identifies the radial
derivative of the actual center. The order-one center estimates compare it
to the frozen center coefficient on both sides. -/
theorem frozenCenter_le_of_common_annularGauge
    {c c' p : Point n} (hc : 0 < c.1) (hc' : 0 < c'.1)
    {g g' : Point n → Vec d × B} {w w' : Point n → E}
    {χ χ' : E} {b b' : B} {a a' a₀ a₀' : Vec d} {L L' : Vec n →L[ℝ] Vec d}
    {e e' : Point n} {M M' α : ℝ}
    (he : e ∈ ball ((1, 0) : Point n) (1/8)) (he' : e' ∈ ball ((1, 0) : Point n) (1/8))
    (hp : p = spineRescale c.2 c.1 e) (hp' : p = spineRescale c'.2 c'.1 e')
    (hg : ContDiffAt ℝ ∞ g e) (hg' : ContDiffAt ℝ ∞ g' e')
    (hAgree : EqOn (physicalAnnularGauge c a₀ g) (physicalAnnularGauge c' a₀' g')
      (physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c'))
    (h : WeightedNormalizedSliceBounds (fun q => (L q.2 + q.1 • a, b)) g
      (fun q => q.1 • χ) w α M)
    (h' : WeightedNormalizedSliceBounds (fun q => (L' q.2 + q.1 • a', b')) g'
      (fun q => q.1 • χ') w' α M') :
    ‖a - a'‖ ≤ M + M' := by
  let U := Prod.fst ∘ physicalAnnularGauge c a₀ g
  let U' := Prod.fst ∘ physicalAnnularGauge c' a₀' g'
  have hmem : p ∈ physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c' := by
    constructor
    · rw [hp, ← image_spineRescale_unitBaseBall hc]
      exact mem_image_of_mem _ he
    · rw [hp', ← image_spineRescale_unitBaseBall hc']
      exact mem_image_of_mem _ he'
  have heq : U =ᶠ[𝓝 p] U' := eventuallyEq_of_mem
    ((isOpen_ball.inter isOpen_ball).mem_nhds hmem) (fun _ hq => congrArg Prod.fst (hAgree hq))
  have hphys : fderiv ℝ U p = fderiv ℝ U' p := heq.fderiv_eq
  let radial : Point n := (1, 0)
  have hD := fderiv_physicalAnnularCenter hc a₀ hg radial
  have hD' := fderiv_physicalAnnularCenter hc' a₀' hg' radial
  rw [← hp, hphys, hp', hD'] at hD
  have h₀ := frozenCenter_le_of_annularComparison he hg h
  have h₁ := frozenCenter_le_of_annularComparison he' hg' h'
  rw [← hD] at h₀
  exact (norm_sub_le_norm_sub_add_norm_sub a (fderiv ℝ (Prod.fst ∘ g') e' radial) a').trans
    (add_le_add ((norm_sub_rev _ _).trans_le h₀) h₁)

end Schauder.Analyticity
