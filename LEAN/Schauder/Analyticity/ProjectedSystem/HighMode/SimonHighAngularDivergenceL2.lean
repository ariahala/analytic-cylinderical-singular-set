import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceBound
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity

/-! # The angular Taylor divergence in the geometric high L² space -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal

noncomputable section

variable {l d n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

open private continuous_angularDivergencePiece from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointField

private def angularDivergenceArrayEval (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) (x : Vec l) :
    (Fin d → H^{(s : ℝ)}(Vec l)) →L[ℝ] Vec d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b => Complex.reCLM.comp
      (((chartBesselPointEvalL hs (Nat.cast_nonneg s) x).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj b)))

private theorem continuous_angularDivergenceArrayEval (hs : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (f : Fin d → H^{(s : ℝ)}(Vec l)) : Continuous (fun x => angularDivergenceArrayEval hs x f) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
  exact continuous_pi fun b => Complex.continuous_re.comp
    (chartBesselContinuousRep hs (Nat.cast_nonneg s) (f b)).continuous

private theorem exists_norm_angularDivergenceArrayEval_le
    (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec l, ‖angularDivergenceArrayEval (d := d) hs x‖ ≤ C := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  obtain ⟨C, hC, hEval⟩ := exists_norm_chartBesselPointEvalL_le hs (Nat.cast_nonneg s)
  refine ⟨‖T‖ * C, mul_nonneg T.opNorm_nonneg hC, fun x => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg T.opNorm_nonneg hC)
  intro f
  let eval := chartBesselPointEvalL hs (Nat.cast_nonneg s) x
  let g (b : Fin d) := (eval (f b)).re
  have hg : ‖g‖ ≤ C * ‖f‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun b =>
    (Complex.abs_re_le_norm _).trans ((eval.le_of_opNorm_le (hEval x) (f b)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm f b) hC))
  change ‖T g‖ ≤ (‖T‖ * C) * ‖f‖
  rw [mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg T.opNorm_nonneg)

private def angularDivergenceAssemblyLinear (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) →ₗ[ℝ] C(Γ, Vec d) := by
  letI := A.chartedSpace
  let ρ := D.angularAdjointPartition
  refine
    { toFun := fun f => ⟨fun θ => -∑ i, D.angularDivergencePiece i (ρ i)
        (fun x => angularDivergenceArrayEval hs x (f i)) θ,
        (continuous_finsetSum _ fun i _ => continuous_angularDivergencePiece D hsphere i
          (ρ i).property.continuous (D.angularAdjointPartition_subordinate i)
          (continuous_angularDivergenceArrayEval hs (f i)).continuousOn).neg⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    ext θ : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Pi.add_apply,
      AnnularChartCover.angularDivergencePiece, map_add, smul_add, Finset.sum_add_distrib, neg_add]
  · intro c f
    ext θ : 1
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, Pi.smul_apply,
      AnnularChartCover.angularDivergencePiece, map_smul, RingHom.id_apply, smul_neg]
    rw [Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => smul_comm _ c _)

private theorem exists_norm_angularDivergenceAssemblyLinear_le (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ C : ℝ, ∀ f, ‖angularDivergenceAssemblyLinear D hsphere hs f‖ ≤ C * ‖f‖ := by
  let _ := A.chartedSpace
  let ρ (i : Fin D.count) : C(Γ, ℝ) :=
    ⟨D.angularAdjointPartition i, (D.angularAdjointPartition i).property.continuous⟩
  choose m M hm _ hμ using fun i : Fin D.count =>
    A.exists_chartDensity_bounds_on_compact (D.index i) (isCompact_closedBall (D.center i) (D.radius i))
      (closedBall_subset_simonAngularSource D i)
  obtain ⟨C, hC, hEval⟩ := exists_norm_angularDivergenceArrayEval_le (d := d) hs
  let K (i : Fin D.count) := (‖ρ i‖ / m i) * C
  have hK (i : Fin D.count) : 0 ≤ K i := mul_nonneg (div_nonneg (norm_nonneg _) (hm i).le) hC
  refine ⟨∑ i, K i, fun f => (ContinuousMap.norm_le _ (mul_nonneg
    (Finset.sum_nonneg fun i _ => hK i) (norm_nonneg _))).mpr fun θ => ?_⟩
  change ‖-∑ i, D.angularDivergencePiece i (ρ i) (fun x => angularDivergenceArrayEval hs x (f i)) θ‖ ≤ _
  rw [norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let e := A.param (D.index i)
  by_cases hθ : θ ∈ tsupport (ρ i)
  · obtain ⟨x, hx, rfl⟩ := D.angularAdjointPartition_subordinate i hθ
    have hx' := ball_subset_closedBall hx
    have hsrc := closedBall_subset_simonAngularSource D i hx'
    let μ := Real.sqrt (linkChartMetric e x).det
    have hμx : m i ≤ μ := (hμ i x hx').1
    have hμ₀ : 0 ≤ μ := (hm i).le.trans hμx
    have hcoef : ‖ρ i (e x) / μ‖ ≤ ‖ρ i‖ / m i := by
      rw [norm_div, Real.norm_of_nonneg hμ₀]
      exact (div_le_div_of_nonneg_right ((ρ i).norm_coe_le_norm (e x)) hμ₀).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) (hm i) hμx)
    have hg : ‖angularDivergenceArrayEval hs x (f i)‖ ≤ C * ‖f‖ :=
      ((angularDivergenceArrayEval hs x).le_of_opNorm_le (hEval x) (f i)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) hC)
    change ‖(ρ i (e x) / Real.sqrt (linkChartMetric e (e.symm (e x))).det) •
      (sphericalNormalFiber Γ (e x)).starProjection (angularDivergenceArrayEval hs (e.symm (e x)) (f i))‖ ≤ _
    rw [e.left_inv hsrc, norm_smul]
    exact (mul_le_mul hcoef (((sphericalNormalFiber Γ (e x)).norm_starProjection_apply_le _).trans hg)
      (norm_nonneg _) (div_nonneg (norm_nonneg _) (hm i).le)).trans_eq (mul_assoc _ _ _).symm
  · have hzero : ρ i θ = 0 := image_eq_zero_of_notMem_tsupport hθ
    rw [AnnularChartCover.angularDivergencePiece, hzero, zero_div, zero_smul, norm_zero]
    exact mul_nonneg (hK i) (norm_nonneg _)

/-- Assemble the negative angular divergence using the chart partition,
the normal projections and the conversion from chart density to link volume. -/
def AnnularChartCover.angularDivergenceAdjointCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) →L[ℝ] C(Γ, Vec d) :=
  (angularDivergenceAssemblyLinear D hsphere hs).mkContinuous
    (exists_norm_angularDivergenceAssemblyLinear_le D hsphere hs).choose
    (exists_norm_angularDivergenceAssemblyLinear_le D hsphere hs).choose_spec

omit [CompactSpace Γ] in
private theorem simonHighL2Space_isClosed (k : ℕ) : IsClosed (simonHighL2Space A k : Set (LinkJetL2 A 0)) :=
  (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).inter
    (simonModelLowSpace A k).isClosed_orthogonal

/-- The angular adjoint assembly followed by the geometric high projection. -/
def AnnularChartCover.angularDivergenceHighL2CLM (D : AnnularChartCover A) (k : ℕ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) →L[ℝ] LinkJetL2 A 0 :=
  letI : CompleteSpace (simonHighL2Space A k) := (simonHighL2Space_isClosed (A := A) k).completeSpace_coe
  (simonHighL2Space A k).starProjection.comp ((linkContinuousJetL A).comp (D.angularDivergenceAdjointCLM hsphere hs))

theorem AnnularChartCover.angularDivergenceHighL2CLM_mem (D : AnnularChartCover A) (k : ℕ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (f : Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) :
    D.angularDivergenceHighL2CLM k hsphere hs f ∈ simonHighL2Space A k := by
  let _ : CompleteSpace (simonHighL2Space A k) := (simonHighL2Space_isClosed (A := A) k).completeSpace_coe
  exact (simonHighL2Space A k).starProjection_apply_mem _

/-- When a classical divergence is represented on each chart core, the
geometric high assembly pairs with smooth high tests by the classical
partition formula for the negative divergence. -/
theorem AnnularChartCover.angularDivergenceHighL2CLM_pairing (D : AnnularChartCover A) (k : ℕ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (f : Fin D.count → Fin d → H^{(s : ℝ)}(Vec l))
    (F : Fin D.count → Vec l → Vec d)
    (hF : ∀ i x, x ∈ ball (D.center i) (D.radius i) →
      ∀ b, (chartBesselPointEvalL hs (Nat.cast_nonneg s) x (f i b)).re = F i x b)
    (u : SmoothNormalSection A) (hu : is_high_link_section A k (smoothLinkSobolev A hsphere 0 u)) :
    letI := A.chartedSpace
    ⟪D.angularDivergenceHighL2CLM k hsphere hs f, (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ =
      -(∑ i, ∫ x in ball (D.center i) (D.radius i), D.angularAdjointPartition i (A.param (D.index i) x) *
        ⟪F i x, (u.val (A.param (D.index i) x)).val⟫_ℝ) := by
  let _ := A.chartedSpace
  let _ : CompleteSpace (simonHighL2Space A k) := (simonHighL2Space_isClosed (A := A) k).completeSpace_coe
  let g (i : Fin D.count) (x : Vec l) := angularDivergenceArrayEval hs x (f i)
  obtain ⟨V, hV, _, hInt⟩ := D.exists_normalDivergenceField hsphere
    (fun i => D.angularAdjointPartition i) (fun i => (D.angularAdjointPartition i).property.continuous)
    D.angularAdjointPartition_subordinate g (fun i => (continuous_angularDivergenceArrayEval hs (f i)).continuousOn)
  have hAdj : D.angularDivergenceAdjointCLM hsphere hs f = -V := by
    ext θ : 1
    change -(∑ i, D.angularDivergencePiece i (D.angularAdjointPartition i) (g i) θ) = -V θ
    rw [hV]
  have hu' : (smoothLinkSobolev A hsphere 0 u).val ∈ simonHighL2Space A k :=
    ⟨(smoothLinkSobolev A hsphere 0 u).property, (simonModel_high_iff_orthogonal A _).mp
      (by simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hu)⟩
  change ⟪(simonHighL2Space A k).starProjection (linkContinuousJetL A
    (D.angularDivergenceAdjointCLM hsphere hs f)), (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ = _
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hu',
    hAdj, map_neg, inner_neg_left]
  let uC := simonJacobiFixedField A u
  rw [← linkContinuousJetL_eq_smoothLinkSobolev A hsphere u uC (fun _ => rfl),
    inner_linkContinuousJetL, neg_inj]
  change (∫ θ, ⟪V θ, (u.val θ).val⟫_ℝ ∂A.riemannianVolume) = _
  rw [hInt u]
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have he : g i x = F i x := by
    ext b
    exact hF i x hx b
  rw [he]

/-- The high L² assembly preserves the quadratic cylinder Hölder estimate
of the chart divergence array. -/
theorem AnnularChartCover.cylHolder_angularDivergenceHighL2CLM_le (D : AnnularChartCover A) (k : ℕ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (α : ℝ≥0) (R C B : ℝ) (f : Point n → Fin D.count → Fin d → H^{(s : ℝ)}(Vec l))
    (hf : cylHolder α R f ≤ ENNReal.ofReal (C * B ^ 2)) :
    cylHolder α R (fun p => D.angularDivergenceHighL2CLM k hsphere hs (f p)) ≤
      ENNReal.ofReal ((‖D.angularDivergenceHighL2CLM k hsphere hs‖ * C) * B ^ 2) := by
  let T := D.angularDivergenceHighL2CLM k hsphere hs
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R f).trans ?_
  change (‖T‖₊ : ℝ≥0∞) * cylHolder α R f ≤ ENNReal.ofReal ((‖T‖ * C) * B ^ 2)
  rw [mul_assoc, ENNReal.ofReal_mul T.opNorm_nonneg, ofReal_norm]
  exact mul_le_mul_right hf _

end
end Schauder.Analyticity
