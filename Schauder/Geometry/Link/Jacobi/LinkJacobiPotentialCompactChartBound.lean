import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameContinuous

namespace Schauder

open scoped BigOperators InnerProductSpace

private theorem continuousAt_finset_sum_potential
    {X ι : Type*} [TopologicalSpace X] {p : X}
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ j ∈ s, ContinuousAt (f j) p) :
    ContinuousAt (fun q => ∑ j ∈ s, f j q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem continuousAt_finset_prod_potential
    {X ι : Type*} [TopologicalSpace X] {p : X}
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ j ∈ s, ContinuousAt (f j) p) :
    ContinuousAt (fun q => ∏ j ∈ s, f j q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem continuousAt_chartDet_potential
    {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {p : X} (M : X → Matrix ι ι ℝ)
    (hM : ∀ c e, ContinuousAt (fun q => M q c e) p) :
    ContinuousAt (fun q => (M q).det) p := by
  classical
  let term (σ : Equiv.Perm ι) (q : X) : ℝ :=
    Equiv.Perm.sign σ • ∏ c : ι, M q (σ c) c
  simp only [Matrix.det_apply]
  change ContinuousAt (fun q => ∑ σ : Equiv.Perm ι, term σ q) p
  refine continuousAt_finset_sum_potential Finset.univ term (fun σ _ => ?_)
  have hprod : ContinuousAt (fun q => ∏ c : ι, M q (σ c) c) p :=
    continuousAt_finset_prod_potential Finset.univ
      (fun c q => M q (σ c) c) (fun c _ => hM (σ c) c)
  have hsign : ContinuousAt (fun _ : X => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
    continuousAt_const
  apply (hsign.mul hprod).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q => by
    simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]

/-- The chart coefficients are continuous without a sphere hypothesis. -/
private theorem continuousAt_projectedCoeff_potential
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (hvec : ∀ c : Fin l, ContinuousAt (linkChartVector (A.param i) c) p)
    (b : Fin l) (a : Fin d) :
    ContinuousAt (fun q => projectedChartCoeff (A.param i) q b a) p := by
  classical
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hg (c e : Fin l) : ContinuousAt (fun q => g q c e) p :=
    (hvec c).inner (hvec e)
  have hadj (c e : Fin l) : ContinuousAt (fun q => (g q).adjugate c e) p := by
    simp only [Matrix.adjugate_apply]
    refine continuousAt_chartDet_potential _ ?_
    intro r s
    by_cases hr : r = e
    · let row : Fin l → ℝ := Pi.single c 1
      change ContinuousAt (fun q => ((g q).updateRow e row) r s) p
      have hc : ContinuousAt (fun _ : Vec l => row s) p := continuousAt_const
      simpa [Matrix.updateRow, Function.update, hr] using hc
    · simpa [Matrix.updateRow, Function.update, hr, Ne.symm hr] using hg r s
  have hne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
    (continuousAt_chartDet_potential g hg).inv₀ hne
  have hinv (c : Fin l) : ContinuousAt (fun q => (g q)⁻¹ b c) p := by
    change ContinuousAt (fun q => Ring.inverse (g q).det * (g q).adjugate b c) p
    have h : ContinuousAt (fun q => (g q).det⁻¹ * (g q).adjugate b c) p :=
      hrecip.mul (hadj b c)
    simpa only [Ring.inverse_eq_inv'] using h
  let E : Vec d := EuclideanSpace.single a 1
  refine continuousAt_finset_sum_potential Finset.univ (fun (c : Fin l) q =>
    (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) ?_
  intro c _
  exact (hinv c).mul ((hvec c).inner continuousAt_const)

/-- A continuous majorant for each frame norm, using only chart smoothness
and contractivity of the normal projection when the link is not on the sphere. -/
private theorem exists_continuous_frame_norm_majorant
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) (a b : Fin d) :
    ∃ F : (A.param i).source → ℝ, Continuous F ∧
      ∀ p, ‖linkSecondFormFrame A i p a b‖ ≤ F p := by
  by_cases hsphere : ∀ θ : Γ, ‖θ.val‖ = 1
  · exact ⟨_, (A.continuous_linkSecondFormFrame hsphere i a b).norm, fun _ => le_rfl⟩
  · let x := A.param i
    let coeff (h j : Fin l) (q : Vec l) :=
      projectedChartCoeff x q h a * projectedChartCoeff x q j b
    let second (h j : Fin l) := chartPartial h (linkChartVector x j)
    let term (h j : Fin l) (q : Vec l) := ‖coeff h j q‖ * ‖second h j q‖
    let F (q : Vec l) := ∑ h : Fin l, ∑ j : Fin l, term h j q
    refine ⟨fun p => F p.val, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro p
      let f (q : Vec l) : Vec d := (x q).val
      have hf : ContDiffAt ℝ 2 f p.val :=
        (A.smooth_param i 2).contDiffAt (x.open_source.mem_nhds p.property)
      have hD : ContDiffAt ℝ 1 (fderiv ℝ f) p.val := hf.fderiv_right (by norm_num)
      have hvec (j : Fin l) : ContDiffAt ℝ 1 (linkChartVector x j) p.val := by
        change ContDiffAt ℝ 1
          (fun q => fderiv ℝ f q (EuclideanSpace.single j 1)) p.val
        exact hD.clm_apply contDiffAt_const
      have hsecond (h j : Fin l) : ContinuousAt (second h j) p.val := by
        have hDj : ContDiffAt ℝ 0 (fderiv ℝ (linkChartVector x j)) p.val :=
          (hvec j).fderiv_right (by norm_num)
        have hh : ContDiffAt ℝ 0 (second h j) p.val := by
          change ContDiffAt ℝ 0
            (fun q => fderiv ℝ (linkChartVector x j) q (EuclideanSpace.single h 1)) p.val
          exact hDj.clm_apply contDiffAt_const
        exact hh.continuousAt
      have hc (h : Fin l) (c : Fin d) :
          ContinuousAt (fun q => projectedChartCoeff x q h c) p.val :=
        continuousAt_projectedCoeff_potential A i p.property
          (fun j => (hvec j).continuousAt) h c
      have ht (h j : Fin l) : ContinuousAt (term h j) p.val :=
        ((hc h a).mul (hc j b)).norm.mul (hsecond h j).norm
      have hF : ContinuousAt F p.val :=
        continuousAt_finset_sum_potential Finset.univ (fun h q => ∑ j : Fin l, term h j q)
          (fun h _ => continuousAt_finset_sum_potential Finset.univ (term h) (fun j _ => ht h j))
      exact hF.comp continuous_subtype_val.continuousAt
    · intro p
      let P := (sphericalNormalFiber Γ (x p.val)).starProjection
      let v (h j : Fin l) : Vec d := coeff h j p.val • P (second h j p.val)
      change ‖∑ h : Fin l, ∑ j : Fin l, v h j‖ ≤ F p.val
      calc
        ‖∑ h : Fin l, ∑ j : Fin l, v h j‖ ≤
            ∑ h : Fin l, ‖∑ j : Fin l, v h j‖ := norm_sum_le _ _
        _ ≤ ∑ h : Fin l, ∑ j : Fin l, term h j p.val := by
          refine Finset.sum_le_sum fun h _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          have hP : ‖P (second h j p.val)‖ ≤ ‖second h j p.val‖ := by
            first
            | exact Submodule.norm_starProjection_apply_le _ _
            | exact Submodule.norm_orthogonalProjection_le _ _
            | exact Submodule.norm_orthogonalProjection_apply_le _ _
            | calc
                ‖P (second h j p.val)‖ ≤ ‖P‖ * ‖second h j p.val‖ :=
                  P.le_opNorm _
                _ ≤ ‖second h j p.val‖ := by
                  rw [← one_mul ‖second h j p.val‖]
                  exact mul_le_mul_of_nonneg_right
                    (Submodule.norm_starProjection_le _) (norm_nonneg _)
          rw [show v h j = coeff h j p.val • P (second h j p.val) from rfl, norm_smul]
          exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)

/-- On a compact chart piece, the Jacobi potential is nonnegative and has a uniform pointwise operator bound. -/
theorem LinkAtlas.exists_jacobi_potential_bound_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) (K : Set (A.param i).source) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ w : Vec d,
      let V := ∑ a : Fin d, ∑ b : Fin d,
        ⟪linkSecondFormFrame A i x a b, w⟫_ℝ • linkSecondFormFrame A i x a b
      ‖V‖ ≤ M * ‖w‖ ∧ 0 ≤ ⟪w, V⟫_ℝ := by
  classical
  choose F hF hframe using
    (fun a b : Fin d => exists_continuous_frame_norm_majorant A i a b)
  let S (x : (A.param i).source) := ∑ a : Fin d, ∑ b : Fin d, F a b x ^ 2
  have hS : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_finset_sum_potential Finset.univ
      (fun a y => ∑ b : Fin d, F a b y ^ 2)
      (fun a _ => continuousAt_finset_sum_potential Finset.univ
        (fun b y => F a b y ^ 2) (fun b _ => (hF a b).continuousAt.pow 2))
  obtain ⟨m, hm⟩ := (hK.image hS).bddAbove
  refine ⟨max 0 m, le_max_left _ _, fun x hx w => ?_⟩
  let B (a b : Fin d) := linkSecondFormFrame A i x a b
  let v (a b : Fin d) : Vec d := ⟪B a b, w⟫_ℝ • B a b
  change ‖∑ a : Fin d, ∑ b : Fin d, v a b‖ ≤ max 0 m * ‖w‖ ∧
    0 ≤ ⟪w, ∑ a : Fin d, ∑ b : Fin d, v a b⟫_ℝ
  constructor
  · have hterm (a b : Fin d) : ‖v a b‖ ≤ F a b x ^ 2 * ‖w‖ := by
      have hB : ‖B a b‖ ≤ F a b x := hframe a b x
      have hsq : ‖B a b‖ ^ 2 ≤ F a b x ^ 2 := by
        simpa only [pow_two] using
          mul_le_mul hB hB (norm_nonneg (B a b)) ((norm_nonneg (B a b)).trans hB)
      calc
        ‖v a b‖ = ‖⟪B a b, w⟫_ℝ‖ * ‖B a b‖ := norm_smul _ _
        _ ≤ (‖B a b‖ * ‖w‖) * ‖B a b‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖B a b‖ ^ 2 * ‖w‖ := by ring
        _ ≤ F a b x ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    have hxM : S x ≤ max 0 m :=
      (hm (show S x ∈ S '' K from ⟨x, hx, rfl⟩)).trans (le_max_right _ _)
    calc
      ‖∑ a : Fin d, ∑ b : Fin d, v a b‖ ≤
          ∑ a : Fin d, ‖∑ b : Fin d, v a b‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, F a b x ^ 2 * ‖w‖ := by
        refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun b _ => hterm a b
      _ = S x * ‖w‖ := by simp only [S, Finset.sum_mul]
      _ ≤ max 0 m * ‖w‖ := mul_le_mul_of_nonneg_right hxM (norm_nonneg _)
  · simp only [inner_sum]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    change 0 ≤ ⟪w, ⟪B a b, w⟫_ℝ • B a b⟫_ℝ
    have hsymm : ⟪w, B a b⟫_ℝ = ⟪B a b, w⟫_ℝ := real_inner_comm _ _
    rw [real_inner_smul_right, hsymm]
    exact mul_self_nonneg _

end Schauder
