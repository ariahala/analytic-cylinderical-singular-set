import Schauder.Geometry.Link.Jets.LinkProjectedSectionDerivRecovery

namespace Schauder

open Filter
open scoped Topology

/-- Differentiate the fixed-section identity twice to recover the part of the second derivative omitted by the projection. -/
theorem sub_projected_second_fderiv_eq_of_eventually_fixed {l d : ℕ}
    {P : Vec l → Vec d →L[ℝ] Vec d} {u : Vec l → Vec d} {x : Vec l}
    (hP : ContDiffAt ℝ 2 P x) (hu : ContDiffAt ℝ 2 u x)
    (hfixed : (fun y => P y (u y)) =ᶠ[𝓝 x] u) (v w : Vec l) :
    fderiv ℝ (fun y => fderiv ℝ u y w) x v -
        P x (fderiv ℝ (fun y => fderiv ℝ u y w) x v) =
      (fderiv ℝ (fun y => fderiv ℝ P y w) x v) (u x) +
        (fderiv ℝ P x w) (fderiv ℝ u x v) +
        (fderiv ℝ P x v) (fderiv ℝ u x w) := by
  have eventuallyDifferentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Vec l → E} (hf : ContDiffAt ℝ 2 f x) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    have hLocal : ∃ s ∈ 𝓝 x, ContDiffOn ℝ 1 f s :=
      hf.contDiffOn (by decide) (by decide)
    obtain ⟨s, hs, hfs⟩ := hLocal
    obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hs
    filter_upwards [ht.mem_nhds hxt] with y hy
    have hsy : s ∈ 𝓝 y := mem_of_superset (ht.mem_nhds hy) hts
    exact (hfs.contDiffAt hsy).differentiableAt (by decide)
  have evalDeriv {Q : Vec l → Vec d →L[ℝ] Vec d} {a : Vec l → Vec d}
      {y : Vec l} (hQ : DifferentiableAt ℝ Q y) (ha : DifferentiableAt ℝ a y)
      (z : Vec l) :
      fderiv ℝ (fun b => Q b (a b)) y z =
        (fderiv ℝ Q y z) (a y) + Q y (fderiv ℝ a y z) := by
    have h := (hQ.hasFDerivAt.clm_apply ha.hasFDerivAt).fderiv
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using
      congrArg (fun D : Vec l →L[ℝ] Vec d => D z) h
  let A : Vec l → Vec d →L[ℝ] Vec d := fun y => fderiv ℝ P y w
  let B : Vec l → Vec d := fun y => fderiv ℝ u y w
  obtain ⟨t, htFixed, htOpen, hxt⟩ := mem_nhds_iff.mp hfixed
  have hFirst : B =ᶠ[𝓝 x] (fun y => A y (u y) + P y (B y)) := by
    filter_upwards [htOpen.mem_nhds hxt, eventuallyDifferentiable hP,
      eventuallyDifferentiable hu] with y hy hPy huy
    have hty : t ∈ 𝓝 y := htOpen.mem_nhds hy
    have hFixedAt : (fun b => P b (u b)) =ᶠ[𝓝 y] u :=
      mem_of_superset hty htFixed
    have hEq : fderiv ℝ (fun b => P b (u b)) y = fderiv ℝ u y :=
      (huy.hasFDerivAt.congr_of_eventuallyEq hFixedAt).fderiv
    calc
      B y = fderiv ℝ (fun b => P b (u b)) y w :=
        congrArg (fun D : Vec l →L[ℝ] Vec d => D w) hEq.symm
      _ = A y (u y) + P y (B y) := evalDeriv hPy huy w
  have hP₁ : ContDiffAt ℝ 1 (fderiv ℝ P) x :=
    hP.fderiv_right (by decide)
  have hu₁ : ContDiffAt ℝ 1 (fderiv ℝ u) x :=
    hu.fderiv_right (by decide)
  have hw : DifferentiableAt ℝ (fun _ : Vec l => w) x := by fun_prop
  have hA : DifferentiableAt ℝ A x :=
    (hP₁.differentiableAt (by decide)).clm_apply hw
  have hB : DifferentiableAt ℝ B x :=
    (hu₁.differentiableAt (by decide)).clm_apply hw
  have hPx : DifferentiableAt ℝ P x := hP.differentiableAt (by decide)
  have hux : DifferentiableAt ℝ u x := hu.differentiableAt (by decide)
  have hLeft := hA.clm_apply hux
  have hRight := hPx.clm_apply hB
  have hSum : HasFDerivAt (fun y => A y (u y) + P y (B y))
      (fderiv ℝ (fun y => A y (u y)) x + fderiv ℝ (fun y => P y (B y)) x) x :=
    hLeft.hasFDerivAt.add hRight.hasFDerivAt
  have hSecond : fderiv ℝ B x v =
      fderiv ℝ (fun y => A y (u y) + P y (B y)) x v :=
    congrArg (fun D : Vec l →L[ℝ] Vec d => D v)
      ((hSum.congr_of_eventuallyEq hFirst).fderiv.trans hSum.fderiv.symm)
  have hSumApply : fderiv ℝ (fun y => A y (u y) + P y (B y)) x v =
      fderiv ℝ (fun y => A y (u y)) x v + fderiv ℝ (fun y => P y (B y)) x v := by
    simpa only [ContinuousLinearMap.add_apply] using
      congrArg (fun D : Vec l →L[ℝ] Vec d => D v) hSum.fderiv
  change fderiv ℝ B x v - P x (fderiv ℝ B x v) =
    (fderiv ℝ A x v) (u x) + A x (fderiv ℝ u x v) + (fderiv ℝ P x v) (B x)
  calc
    _ = fderiv ℝ (fun y => A y (u y) + P y (B y)) x v - P x (fderiv ℝ B x v) :=
      congrArg (fun z : Vec d => z - P x (fderiv ℝ B x v)) hSecond
    _ = _ := by
      rw [hSumApply, evalDeriv hA hux v, evalDeriv hPx hB v]
      abel

end Schauder
