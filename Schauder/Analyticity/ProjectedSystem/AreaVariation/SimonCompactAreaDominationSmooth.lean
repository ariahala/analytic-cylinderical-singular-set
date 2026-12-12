import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration

/-! # Regularity of the area variation at compactly supported smooth tests -/

namespace Schauder.Analyticity

open Set Filter Matrix
open scoped Topology ContDiff
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
open private det_modelSplitFrame from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration
open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a positive radius, three joint derivatives of the chart displacement
give two joint derivatives of the normalized Gram area whenever its frame has
positive Gram determinant. -/
theorem contDiffAt_simonModelDisplacedAreaDensity_family
    (D : E → Point n → Γ → Vec d) (i : Fin A.count) {t : E} {p : Point n} {x : Vec l}
    (hp : p.1 ≠ 0) (hx : x ∈ (A.param i).source)
    (hD : ContDiffAt ℝ 3 (fun z : E × Point n × Vec l => D z.1 z.2.1 (A.param i z.2.2)) (t,p,x))
    (hdet : (gram ℝ (fun j => simonModelBaseAngularFrame A i x j +
      simonHorizontalAccelerationFrame A (D t) p i x j)).det ≠ 0) :
    ContDiffAt ℝ 2 (fun z : E × Point n × Vec l =>
      simonModelDisplacedAreaDensity A (fun _ => D z.1) z.2.1 i z.2.2 0) (t,p,x) := by
  let Z := E × Point n × Vec l
  let q : Z := (t,p,x)
  let e := A.param i
  let X := fun w : Vec l => (e w).val
  have hx' : ContDiffAt ℝ 3 X x := (A.smooth_param i 3).contDiffAt (e.open_source.mem_nhds hx)
  have hxx : ContDiffAt ℝ 2 (fun z : Z => z.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
  have hpp : ContDiffAt ℝ 2 (fun z : Z => z.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
  have hrr := contDiffAt_fst.comp q hpp
  let S := (splitCoords d n).symm.toContinuousLinearMap
  have hF (j : Fin (n+1) ⊕ Fin l) :
      ContDiffAt ℝ 2 (fun z : Z => simonModelBaseAngularFrame A i z.2.2 j) q := by
    cases j with
    | inl j =>
      exact S.contDiff.contDiffAt.comp q
        ((((hx'.of_le (by norm_num)).comp q hxx).const_smul _).prodMk contDiffAt_const)
    | inr j =>
      exact S.contDiff.contDiffAt.comp q
        ((((hx'.fderiv_right (m := 2) (by norm_num)).comp q hxx).clm_apply contDiffAt_const).prodMk
          contDiffAt_const)
  have hB (j : Fin (n+1) ⊕ Fin l) :
      ContDiffAt ℝ 2 (fun z : Z => simonHorizontalAccelerationFrame A (D z.1) z.2.1 i z.2.2 j) q := by
    cases j with
    | inl j =>
      have hw : ContDiffAt ℝ 3 (Function.uncurry (fun (z : Z) (p' : Point n) =>
          D z.1 p' (e z.2.2))) (q,p) := by
        apply hD.comp (f := fun w : Z × Point n => (w.1.1,w.2,w.1.2.2)) (q,p)
        exact (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
          (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)))
      exact S.contDiff.contDiffAt.comp q
        (((hw.fderiv hpp (by norm_num)).clm_apply contDiffAt_const).prodMk contDiffAt_const)
    | inr j =>
      have hw : ContDiffAt ℝ 3 (Function.uncurry (fun (z : Z) (x' : Vec l) =>
          D z.1 z.2.1 (e x'))) (q,x) := by
        apply hD.comp (f := fun w : Z × Vec l => (w.1.1,w.1.2.1,w.2)) (q,x)
        exact (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
          ((contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)).prodMk contDiffAt_snd)
      exact S.contDiff.contDiffAt.comp q
        (((hrr.inv hp).smul ((hw.fderiv hxx (by norm_num)).clm_apply contDiffAt_const)).prodMk contDiffAt_const)
  have hG : ContDiffAt ℝ 2 (fun z : Z => (gram ℝ (fun j => simonModelBaseAngularFrame A i z.2.2 j +
      simonHorizontalAccelerationFrame A (D z.1) z.2.1 i z.2.2 j)).det) q := by
    simp only [Matrix.det_apply', Matrix.gram_apply]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    exact contDiffAt_prod fun j _ => ((hF (σ j)).add (hB _)).inner ℝ ((hF j).add (hB _))
  have hdensity : ContDiffAt ℝ 2 (fun y => Real.sqrt (linkChartMetric e y).det) x :=
    ((contDiffOn_chartDensity A i).contDiffAt (e.open_source.mem_nhds hx)).of_le (by norm_num)
  have hden := hdensity.comp q hxx
  exact (hG.sqrt hdet).div hden
    (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'

/-- At zero displacement the regular reference frame supplies the determinant condition. -/
theorem contDiffAt_simonModelDisplacedAreaDensity_family_zero
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (D : E → Point n → Γ → Vec d)
    {e₀ : E} (h₀ : ∀ p θ, D e₀ p θ = 0) (i : Fin A.count) {p : Point n} {x : Vec l}
    (hp : 0 < p.1) (hx : x ∈ (A.param i).source)
    (hD : ContDiffAt ℝ 3 (fun z : E × Point n × Vec l => D z.1 z.2.1 (A.param i z.2.2)) (e₀,p,x)) :
    ContDiffAt ℝ 2 (fun z : E × Point n × Vec l =>
      simonModelDisplacedAreaDensity A (fun _ => D z.1) z.2.1 i z.2.2 0) (e₀,p,x) := by
  apply contDiffAt_simonModelDisplacedAreaDensity_family D i hp.ne' hx hD
  have hframe (j) : simonHorizontalAccelerationFrame A (D e₀) p i x j = 0 := by
    rw [show D e₀ = fun _ _ => 0 from funext fun p => funext (h₀ p)]
    cases j <;> simp [simonHorizontalAccelerationFrame,dirDeriv,chartPartial,Function.comp_def]
  simp only [hframe,add_zero,det_modelSplitFrame hs n i hx]
  exact (A.posDef_chartMetric hx).det_pos.ne'

end
end Schauder.Analyticity
