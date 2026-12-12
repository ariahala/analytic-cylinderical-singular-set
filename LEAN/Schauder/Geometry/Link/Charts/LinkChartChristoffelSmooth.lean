import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped InnerProductSpace ContDiff Manifold BigOperators

/-- The induced Christoffel coefficients are smooth on the open chart source. -/
theorem LinkAtlas.contDiffOn_linkChristoffel {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (a b c : Fin l) (m : ℕ) :
    ContDiffOn ℝ m (fun p => linkChristoffel (A.param i) p a b c)
      (A.param i).source := by
  classical
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  letI := A.chartedSpace
  letI := A.isManifold
  let x := A.param i
  let f : Vec l → Vec d := fun q => (x q).val
  have hf : ContDiffAt ℝ ∞ f p := by
    have h : ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) ∞ f p :=
      (A.contMDiff_subtype_val (x p)).comp p (A.contMDiffAt_param hp)
    exact contMDiffAt_iff_contDiffAt.mp h
  have hpartial (v : Vec l → Vec d) (j : Fin l) (n : ℕ)
      (hv : ContDiffAt ℝ (n + 1 : ℕ) v p) :
      ContDiffAt ℝ n (chartPartial j v) p := by
    have hD : ContDiffAt ℝ n (fderiv ℝ v) p := by
      apply hv.fderiv_right
      first
      | exact_mod_cast (le_refl (n + 1))
      | simp [Nat.cast_add]
    change ContDiffAt ℝ n (fun q => fderiv ℝ v q (EuclideanSpace.single j 1)) p
    exact hD.clm_apply contDiffAt_const
  have hvec (j : Fin l) (n : ℕ) : ContDiffAt ℝ n (linkChartVector x j) p := by
    unfold linkChartVector
    exact hpartial f j n (contDiffAt_infty.mp hf (n + 1))
  have hsecond : ContDiffAt ℝ m (chartPartial a (linkChartVector x b)) p :=
    hpartial (linkChartVector x b) a m (hvec b (m + 1))
  let g := linkChartMetric x
  have hg (r s : Fin l) : ContDiffAt ℝ m (fun q => g q r s) p := by
    change ContDiffAt ℝ m
      (fun q => ⟪linkChartVector x r q, linkChartVector x s q⟫_ℝ) p
    apply ContDiffAt.inner
    · exact hvec r m
    · exact hvec s m
  have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
      (hM : ∀ r s, ContDiffAt ℝ m (fun q => M q r s) p) :
      ContDiffAt ℝ m (fun q => (M q).det) p := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    suffices hprod : ∀ t : Finset (Fin l),
        ContDiffAt ℝ m (fun q => ∏ j ∈ t, M q (σ j) j) p from hprod Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty]
        exact contDiffAt_const
    | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact (hM (σ j) j).mul ih
  have hdet_ne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContDiffAt ℝ m (fun q => ((g q).det)⁻¹) p :=
    (hdet g hg).inv hdet_ne
  have hadj (r s : Fin l) : ContDiffAt ℝ m (fun q => (g q).adjugate r s) p := by
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro u v
    first
    | simp only [Matrix.updateRow_apply]
    | simp only [Matrix.updateCol_apply]
    split <;> first | exact contDiffAt_const | exact hg u v
  have hinv (r s : Fin l) : ContDiffAt ℝ m (fun q => (g q)⁻¹ r s) p := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      using hrecip.mul (hadj r s)
  change ContDiffAt ℝ m (fun q => ∑ j : Fin l,
    (g q)⁻¹ c j * ⟪chartPartial a (linkChartVector x b) q, linkChartVector x j q⟫_ℝ) p
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.mul
  · exact hinv c j
  · apply ContDiffAt.inner
    · exact hsecond
    · exact hvec j m

end Schauder
