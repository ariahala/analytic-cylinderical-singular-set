import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryLinearChart
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Operator.Holder

/-! # Hölder bounds for the coupled lower-order Jacobi terms -/

namespace Schauder.Analyticity

open Set
open scoped BigOperators NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem holderOnWith_three_mul_of_low_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (Vec l)} (hS : Convex ℝ S) {α N : ℝ≥0} (hα : α ≤ 1)
    {g : Vec l → E} (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hval : ∀ x ∈ S, ‖g x‖ ≤ N) (hder : ∀ x ∈ S, ‖fderiv ℝ g x‖ ≤ N) :
    HolderOnWith (3 * N) α g S := by
  have hL : LipschitzOnWith N g S := Convex.lipschitzOnWith_of_nnNorm_fderiv_le hg
    (fun x hx => by exact_mod_cast hder x hx) hS
  have h := hL.holderOnWith_of_norm_le hval hα
  convert h using 1
  ring

private theorem holderOnWith_apply_of_low_bounds {S : Set (Vec l)} {α L M N : ℝ≥0}
    {a : Vec l → (Vec d →L[ℝ] Vec d)} {w : Vec l → Vec d}
    (ha : HolderOnWith L α a S) (hw : HolderOnWith (3 * N) α w S)
    (hA : ∀ x ∈ S, ‖a x‖ ≤ M) (hW : ∀ x ∈ S, ‖w x‖ ≤ N) :
    HolderOnWith ((‖ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)‖₊ * (M * 3 + L)) * N)
      α (fun x => a x (w x)) S := by
  let B := ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)
  have hc : ‖B‖₊ * (M * (3 * N) + N * L) = (‖B‖₊ * (M * 3 + L)) * N := by ring
  have h := B.holderOnWith_comp₂ ha hw hA hW
  rw [hc] at h
  simpa only [B, ContinuousLinearMap.id_apply] using h

/-- On a compact convex chart set, the scalar principal datum has Hölder
constant at most the ambient datum's constant plus a fixed multiple of the
supremum bounds on the solution and its derivatives through order two. -/
theorem exists_holderOnWith_shiftedJacobiPrincipalChartForcing (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ)
    {S : Set (Vec l)} (hS : Convex ℝ S) (hSc : IsCompact S)
    (hsource : S ⊆ (A.param i).source) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {u f : Vec l → Vec d} {M N : ℝ≥0},
      ContDiffOn ℝ 2 u (A.param i).source →
      (∀ x ∈ S, ‖u x‖ ≤ N) → (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N) →
      (∀ x ∈ S, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N) → HolderOnWith M α f S →
      ∀ j : Fin d, HolderOnWith (M + C * N) α
        (fun x => shiftedJacobiPrincipalChartForcing A i shift u f x j) S := by
  let B := linkJacobiChartFirstCoefficient A i
  let Z : Vec l → (Vec d →L[ℝ] Vec d) := fun x =>
    linkJacobiChartZeroCoefficient A i x + shift • ContinuousLinearMap.id ℝ (Vec d)
  have hB (c : Fin l) : ContDiffOn ℝ 1 (B c) S :=
    (contDiffOn_infty.mp (A.contDiffOn_linkJacobiChartFirstCoefficient hsphere i c) 1).mono hsource
  have hZ : ContDiffOn ℝ 1 Z S :=
    ((contDiffOn_infty.mp (A.contDiffOn_linkJacobiChartZeroCoefficient hsphere i) 1).mono hsource).add
      contDiffOn_const
  choose LB hLB using fun c => (hB c).exists_holderOnWith hS hSc hα
  choose MB hMB using fun c => hSc.exists_bound_of_continuousOn (hB c).continuousOn
  obtain ⟨LZ, hLZ⟩ := hZ.exists_holderOnWith hS hSc hα
  obtain ⟨MZ, hMZ⟩ := hSc.exists_bound_of_continuousOn hZ.continuousOn
  let CB (c : Fin l) := ‖ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)‖₊ *
    ((MB c).toNNReal * 3 + LB c)
  let CZ := ‖ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)‖₊ * (MZ.toNNReal * 3 + LZ)
  refine ⟨(∑ c, CB c) + CZ, ?_⟩
  intro u f M N hu h0 h1 h2 hf j
  have hAt (x : Vec l) (hx : x ∈ S) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt ((A.param i).open_source.mem_nhds (hsource hx))
  have hU : HolderOnWith (3 * N) α u S := holderOnWith_three_mul_of_low_bounds hS hα
    (fun x hx => (hAt x hx).differentiableAt (by decide)) h0 h1
  have hD : HolderOnWith (3 * N) α (fderiv ℝ u) S := by
    apply holderOnWith_three_mul_of_low_bounds hS hα
      (fun x hx => ((hAt x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero) h1
    intro x hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2 x hx
  let e (c : Fin l) : Vec l := EuclideanSpace.single c 1
  have he (c : Fin l) : ‖e c‖ = 1 := by simp [e]
  have hPbound (c : Fin l) (x : Vec l) (hx : x ∈ S) : ‖chartPartial c u x‖ ≤ N := by
    change ‖fderiv ℝ u x (e c)‖ ≤ N
    simpa only [he, mul_one] using ((fderiv ℝ u x).le_opNorm (e c)).trans
      (mul_le_mul_of_nonneg_right (h1 x hx) (norm_nonneg _))
  have hP (c : Fin l) : HolderOnWith (3 * N) α (chartPartial c u) S := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    calc
      dist (chartPartial c u x) (chartPartial c u y) =
          ‖(fderiv ℝ u x - fderiv ℝ u y) (e c)‖ := by
        simp only [dist_eq_norm, ContinuousLinearMap.sub_apply, chartPartial, e]
      _ ≤ ‖fderiv ℝ u x - fderiv ℝ u y‖ * ‖e c‖ :=
        (fderiv ℝ u x - fderiv ℝ u y).le_opNorm (e c)
      _ = dist (fderiv ℝ u x) (fderiv ℝ u y) := by rw [he, mul_one, dist_eq_norm]
      _ ≤ _ := hD.dist_le hx hy
  have hFirst (c : Fin l) : HolderOnWith (CB c * N) α
      (fun x => B c x (chartPartial c u x)) S :=
    holderOnWith_apply_of_low_bounds (hLB c) (hP c)
      (fun x hx => (hMB c x hx).trans (Real.le_coe_toNNReal _)) (hPbound c)
  have hSum : HolderOnWith (∑ c, CB c * N) α
      (fun x => ∑ c, B c x (chartPartial c u x)) S := by
    apply HolderWith.restrict_iff.mp
    exact HolderWith.sum (fun c _ => HolderWith.restrict_iff.mpr (hFirst c))
  have hZero : HolderOnWith (CZ * N) α (fun x => Z x (u x)) S :=
    holderOnWith_apply_of_low_bounds hLZ hU
      (fun x hx => (hMZ x hx).trans (Real.le_coe_toNNReal _)) h0
  have hAmbient : HolderOnWith (M + ((∑ c, CB c) + CZ) * N) α
      (shiftedJacobiPrincipalChartForcing A i shift u f) S := by
    rw [add_mul, Finset.sum_mul]
    apply (hf.sub (hSum.add hZero)).congr
    intro x _
    simp only [Pi.sub_apply, Pi.add_apply, shiftedJacobiPrincipalChartForcing, B, Z,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, add_assoc]
  let F := shiftedJacobiPrincipalChartForcing A i shift u f
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  calc
    dist (F x j) (F y j) = ‖(F x - F y) j‖ := by rw [dist_eq_norm, PiLp.sub_apply]
    _ ≤ ‖F x - F y‖ := PiLp.norm_apply_le _ _
    _ = dist (F x) (F y) := (dist_eq_norm _ _).symm
    _ ≤ _ := hAmbient.dist_le hx hy

end

end Schauder.Analyticity
