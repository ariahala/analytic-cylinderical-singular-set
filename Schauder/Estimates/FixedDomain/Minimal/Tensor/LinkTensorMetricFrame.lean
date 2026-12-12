import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetricCoordinate
import Schauder.Geometry.Link.Charts.LinkProjectedChartVector

/-! The parallel metric product in the projected ambient frame. -/

namespace Schauder

open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Separate derivative and metric inputs of a projected-frame tensor jet. -/
def linkMetricArgsEquiv (j : ℕ) (β : Type*) :
    ((Fin j → β) × (Fin 2 → β)) ≃ (Fin (2 + j) → β) where
  toFun t := linkMetricJetArgs t.1 t.2
  invFun v := (fun a => v (linkMetricSlotEquiv j (.inl a)),
    fun a => v (linkMetricSlotEquiv j (.inr a)))
  left_inv t := Prod.ext (funext fun a => linkMetricJetArgs_inl t.1 t.2 a)
    (funext fun a => linkMetricJetArgs_inr t.1 t.2 a)
  right_inv v := by
    funext a
    obtain ⟨a, rfl⟩ := (linkMetricSlotEquiv j).surjective a
    rcases a with a | a
    · exact linkMetricJetArgs_inl _ _ a
    · exact linkMetricJetArgs_inr _ _ a

/-- The metric on two projected ambient coordinate vectors. -/
def linkMetricFrameCoeff (A : LinkAtlas l Γ) (i : Fin A.count) (p : Vec l)
    (a : Fin 2 → Fin d) : ℝ :=
  ⟪(projectedTangentCoord ((A.param i) p) (a 0)).val,
    (projectedTangentCoord ((A.param i) p) (a 1)).val⟫_ℝ

theorem linkMetricFrameCoeff_eq_sum (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin 2 → Fin d) :
    (∑ I : Fin 2 → Fin l,
      (∏ b : Fin 2, projectedChartCoeff (A.param i) p (I b) (a b)) *
        linkChartMetric (A.param i) p (I 0) (I 1)) =
      linkMetricFrameCoeff A i p a := by
  let x := A.param i
  unfold linkMetricFrameCoeff projectedTangentCoord
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hp (a 0),
    ← A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hp (a 1)]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  let F (bc : Fin l × Fin l) : ℝ :=
    projectedChartCoeff x p bc.1 (a 0) *
      (projectedChartCoeff x p bc.2 (a 1) * linkChartMetric x p bc.1 bc.2)
  change _ = ∑ b : Fin l, ∑ c : Fin l, F (b, c)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin l))
  intro I
  rw [Fin.prod_univ_two]
  change projectedChartCoeff x p (I 0) (a 0) * projectedChartCoeff x p (I 1) (a 1) *
      linkChartMetric x p (I 0) (I 1) =
    projectedChartCoeff x p (I 0) (a 0) *
      (projectedChartCoeff x p (I 1) (a 1) * linkChartMetric x p (I 0) (I 1))
  exact mul_assoc _ _ _

private theorem linkMetricFrameCoefficient_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → ℝ) (Y Z : κ → ℝ) (W : ι → Vec d) :
    (∑ b, ∑ c, (X b * Y c) • (Z c • W b)) =
      (∑ c, Y c * Z c) • (∑ b, X b • W b) := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [smul_smul]
  exact congrArg (· • W b) (by ring)

private theorem linkFrameTensorJet_metric (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (j : ℕ)
    (a : Fin (2 + j) → Fin d) :
    (∑ I : Fin (2 + j) → Fin l,
      (∏ b : Fin (2 + j), projectedChartCoeff (A.param i) p (I b) (a b)) •
        linkTensorChartJet (A.param i) (metricNormalTensor u.val) j p I) =
      linkMetricFrameCoeff A i p ((linkMetricArgsEquiv j (Fin d)).symm a).2 •
        linkFrameJet (A.param i) u.val j ((linkMetricArgsEquiv j (Fin d)).symm a).1 p := by
  classical
  let x := A.param i
  let aD := ((linkMetricArgsEquiv j (Fin d)).symm a).1
  let aM := ((linkMetricArgsEquiv j (Fin d)).symm a).2
  let X (D : Fin j → Fin l) := ∏ b, projectedChartCoeff x p (D b) (aD b)
  let Y (M : Fin 2 → Fin l) := ∏ b, projectedChartCoeff x p (M b) (aM b)
  let Z (M : Fin 2 → Fin l) := linkChartMetric x p (M 0) (M 1)
  let W (D : Fin j → Fin l) := linkChartJet x u.val j p D
  have hprod (D : Fin j → Fin l) (M : Fin 2 → Fin l) :
      (∏ b : Fin (2 + j), projectedChartCoeff x p (linkMetricJetArgs D M b) (a b)) =
        X D * Y M := by
    rw [← Fintype.prod_equiv (linkMetricSlotEquiv j) _ _ (fun _ => rfl), Fintype.prod_sum_type]
    simp only [linkMetricJetArgs_inl, linkMetricJetArgs_inr]
    rfl
  calc
    _ = ∑ D : Fin j → Fin l, ∑ M : Fin 2 → Fin l, (X D * Y M) • (Z M • W D) := by
      let F (DM : (Fin j → Fin l) × (Fin 2 → Fin l)) : Vec d :=
        (X DM.1 * Y DM.2) • (Z DM.2 • W DM.1)
      change _ = ∑ D : Fin j → Fin l, ∑ M : Fin 2 → Fin l, F (D, M)
      rw [← Fintype.sum_prod_type F]
      apply Fintype.sum_equiv (linkMetricArgsEquiv j (Fin l)).symm
      intro I
      obtain ⟨⟨D, M⟩, rfl⟩ := (linkMetricArgsEquiv j (Fin l)).surjective I
      rw [Equiv.symm_apply_apply]
      change (∏ b : Fin (2 + j), projectedChartCoeff x p (linkMetricJetArgs D M b) (a b)) •
        linkTensorChartJet x (metricNormalTensor u.val) j p (linkMetricJetArgs D M) =
        (X D * Y M) • (Z M • W D)
      rw [hprod, linkTensorChartJet_metric A hsphere u i j D M p hp]
    _ = _ := by
      rw [linkMetricFrameCoefficient_product X Y Z W]
      exact congrArg (fun c => c • linkFrameJet x u.val j aD p)
        (linkMetricFrameCoeff_eq_sum A hp aM)

/-- The parallel product acts on each weighted angular jet by the metric
coefficient in its last two slots. -/
theorem weightedLinkTensorJet_metric (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    {s : ℕ} (t : LinkTensorJetIndex A 2 s) (p : Vec l) :
    weightedLinkTensorJet A (metricNormalTensor u.val) t p =
      linkMetricFrameCoeff A t.2.1 p
        ((linkMetricArgsEquiv t.1.val (Fin d)).symm t.2.2).2 •
      weightedJetComponent A u
        ⟨t.1, (t.2.1, ((linkMetricArgsEquiv t.1.val (Fin d)).symm t.2.2).1)⟩ p := by
  by_cases hp : p ∈ A.integrationCell t.2.1
  · simp only [weightedLinkTensorJet, weightedJetComponent, Set.indicator_of_mem hp]
    exact (congrArg (Real.sqrt (Real.sqrt (linkChartMetric (A.param t.2.1) p).det) • ·)
      (linkFrameTensorJet_metric A hsphere u hp.1 t.1.val t.2.2)).trans
        (smul_comm _ _ _)
  · simp only [weightedLinkTensorJet, weightedJetComponent, Set.indicator_of_notMem hp, smul_zero]

end

end Schauder
