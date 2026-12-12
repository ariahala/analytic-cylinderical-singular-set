import Schauder.MinimalFixedEstimate
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery

/-! Covariant differentiation of the product of a normal section and the link metric. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

open private chartPartial_metric from Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi

/-- The normal-valued quadratic tensor obtained by multiplying by the induced metric. -/
def metricNormalTensor (u : NormalSection Γ) : NormalTensorSection Γ 2 :=
  fun θ =>
    { toFun := fun v => ⟪(v 0).val, (v 1).val⟫_ℝ • u θ
      map_update_add' := by
        intro _ m i v w
        fin_cases i
        · simp [inner_add_left, add_smul]
        · simp [inner_add_right, add_smul]
      map_update_smul' := by
        intro _ m i c v
        fin_cases i
        · simp [real_inner_smul_left, mul_smul]
        · simp [real_inner_smul_right, mul_smul]
      cont := by
        have h (i : Fin 2) : Continuous (fun (v : Fin 2 → linkTangentFiber Γ θ) =>
            (v i).val) := continuous_subtype_val.comp (continuous_apply i)
        change Continuous (fun (v : Fin 2 → linkTangentFiber Γ θ) =>
          ⟪(v 0).val, (v 1).val⟫_ℝ • u θ)
        exact ((h 0).inner (𝕜 := ℝ) (h 1)).smul (continuous_const (y := u θ)) }

theorem metricNormalTensor_apply (u : NormalSection Γ) (θ : Γ)
    (v : Fin 2 → linkTangentFiber Γ θ) :
    (metricNormalTensor u θ v).val = ⟪(v 0).val, (v 1).val⟫_ℝ • (u θ).val :=
  rfl

theorem linkTensorChartValue_metric (A : LinkAtlas l Γ) (u : NormalSection Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (I : Fin 2 → Fin l) :
    linkTensorChartValue (A.param i) (metricNormalTensor u) p I =
      linkChartMetric (A.param i) p (I 0) (I 1) • (u ((A.param i) p)).val := by
  rw [linkTensorChartValue, metricNormalTensor_apply]
  simp only [linkChartMetric, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (A.linkChartVector_mem_tangent hp _)]

/-- The derivative slots precede the two metric slots. -/
def linkMetricSlotEquiv (j : ℕ) : Fin j ⊕ Fin 2 ≃ Fin (2 + j) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm j 2))

/-- Join the derivative slots with the last two slots of the metric. -/
def linkMetricJetArgs {j : ℕ} {β : Type*} (D : Fin j → β) (I : Fin 2 → β) :
    Fin (2 + j) → β :=
  Sum.elim D I ∘ (linkMetricSlotEquiv j).symm

@[simp] theorem linkMetricJetArgs_inl {j : ℕ} {β : Type*}
    (D : Fin j → β) (I : Fin 2 → β) (a : Fin j) :
    linkMetricJetArgs D I (linkMetricSlotEquiv j (.inl a)) = D a := by
  simp [linkMetricJetArgs]

@[simp] theorem linkMetricJetArgs_inr {j : ℕ} {β : Type*}
    (D : Fin j → β) (I : Fin 2 → β) (a : Fin 2) :
    linkMetricJetArgs D I (linkMetricSlotEquiv j (.inr a)) = I a := by
  simp [linkMetricJetArgs]

private theorem linkMetricJetArgs_zero {β : Type*} (D : Fin 0 → β) (I : Fin 2 → β) :
    linkMetricJetArgs D I = I := by
  funext a
  have he : linkMetricSlotEquiv 0 (.inr a) = a := by
    apply Fin.ext
    change 0 + a.val = a.val
    exact Nat.zero_add _
  nth_rw 1 [← he]
  exact linkMetricJetArgs_inr D I a

private theorem linkMetricJetArgs_head {j : ℕ} {β : Type*}
    (D : Fin (j + 1) → β) (I : Fin 2 → β) :
    linkMetricJetArgs D I 0 = D 0 := by
  have he : linkMetricSlotEquiv (j + 1) (.inl 0) = 0 := Fin.ext rfl
  rw [← he, linkMetricJetArgs_inl]

private theorem linkMetricJetArgs_tail {j : ℕ} {β : Type*}
    (D : Fin (j + 1) → β) (I : Fin 2 → β) :
    (fun a : Fin (2 + j) => linkMetricJetArgs D I a.succ) =
      linkMetricJetArgs (fun b : Fin j => D b.succ) I := by
  funext a
  obtain ⟨b, rfl⟩ := (linkMetricSlotEquiv j).surjective a
  rcases b with b | b
  · have he : (linkMetricSlotEquiv j (.inl b)).succ =
        linkMetricSlotEquiv (j + 1) (.inl b.succ) := Fin.ext rfl
    rw [he, linkMetricJetArgs_inl, linkMetricJetArgs_inl]
  · have he : (linkMetricSlotEquiv j (.inr b)).succ =
        linkMetricSlotEquiv (j + 1) (.inr b) := by
      apply Fin.ext
      change j + b.val + 1 = (j + 1) + b.val
      omega
    rw [he, linkMetricJetArgs_inr, linkMetricJetArgs_inr]

private theorem linkMetricJetArgs_succ {j : ℕ} {β : Type*}
    (D : Fin (j + 1) → β) (I : Fin 2 → β) (a : Fin (2 + j)) :
    linkMetricJetArgs D I a.succ = linkMetricJetArgs (fun b : Fin j => D b.succ) I a :=
  congrFun (linkMetricJetArgs_tail D I) a

private theorem update_linkMetricJetArgs_inl {j : ℕ} {β : Type*}
    (D : Fin j → β) (I : Fin 2 → β) (a : Fin j) (c : β) :
    Function.update (linkMetricJetArgs D I) (linkMetricSlotEquiv j (.inl a)) c =
      linkMetricJetArgs (Function.update D a c) I := by
  classical
  funext b
  obtain ⟨b, rfl⟩ := (linkMetricSlotEquiv j).surjective b
  rcases b with b | b
  · by_cases h : b = a
    · subst b
      rw [Function.update_self, linkMetricJetArgs_inl, Function.update_self]
    · rw [Function.update_of_ne (fun he => h (Sum.inl.inj ((linkMetricSlotEquiv j).injective he))),
        linkMetricJetArgs_inl, linkMetricJetArgs_inl, Function.update_of_ne h]
  · rw [Function.update_of_ne (by
        intro he
        cases (linkMetricSlotEquiv j).injective he),
      linkMetricJetArgs_inr, linkMetricJetArgs_inr]

private theorem update_linkMetricJetArgs_inr {j : ℕ} {β : Type*}
    (D : Fin j → β) (I : Fin 2 → β) (a : Fin 2) (c : β) :
    Function.update (linkMetricJetArgs D I) (linkMetricSlotEquiv j (.inr a)) c =
      linkMetricJetArgs D (Function.update I a c) := by
  classical
  funext b
  obtain ⟨b, rfl⟩ := (linkMetricSlotEquiv j).surjective b
  rcases b with b | b
  · rw [Function.update_of_ne (by
        intro he
        cases (linkMetricSlotEquiv j).injective he),
      linkMetricJetArgs_inl, linkMetricJetArgs_inl]
  · by_cases h : b = a
    · subst b
      rw [Function.update_self, linkMetricJetArgs_inr, Function.update_self]
    · rw [Function.update_of_ne (fun he => h (Sum.inr.inj ((linkMetricSlotEquiv j).injective he))),
        linkMetricJetArgs_inr, linkMetricJetArgs_inr, Function.update_of_ne h]

private theorem chartPartial_metric_eq_sum_update (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (a : Fin l) (I : Fin 2 → Fin l) :
    chartPartial a (fun q => linkChartMetric (A.param i) q (I 0) (I 1)) p =
      ∑ b : Fin 2, ∑ c : Fin l, linkChristoffel (A.param i) p a (I b) c *
        linkChartMetric (A.param i) p (Function.update I b c 0) (Function.update I b c 1) := by
  classical
  let x := A.param i
  have heq := congrFun (congrFun (chartPartial_metric A hp a) (I 0)) (I 1)
  change _ = (∑ c, linkChristoffel x p a (I 0) c * linkChartMetric x p c (I 1)) +
    ∑ c, linkChartMetric x p (I 0) c * linkChristoffel x p a (I 1) c at heq
  rw [heq, Fin.sum_univ_two]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Metric compatibility lets all chart derivatives fall on the normal section. -/
theorem linkTensorChartJet_metric (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (j : ℕ) (D : Fin j → Fin l) (I : Fin 2 → Fin l)
    (p : Vec l) (hp : p ∈ (A.param i).source) :
    linkTensorChartJet (A.param i) (metricNormalTensor u.val) j p (linkMetricJetArgs D I) =
      linkChartMetric (A.param i) p (I 0) (I 1) • linkChartJet (A.param i) u.val j p D := by
  classical
  induction j generalizing I p with
  | zero =>
    rw [linkMetricJetArgs_zero]
    exact linkTensorChartValue_metric A u.val hp I
  | succ j ih =>
    let x := A.param i
    let a := D 0
    let D₀ (b : Fin j) := D b.succ
    let S := linkMetricJetArgs D₀ I
    let T := metricNormalTensor u.val
    let g (r : Vec l) := linkChartMetric x r (I 0) (I 1)
    let W (D' : Fin j → Fin l) (r : Vec l) := linkChartJet x u.val j r D'
    let χ := (sphericalNormalFiber Γ (x p)).starProjection
    have he : (fun r => linkTensorChartJet x T j r S) =ᶠ[𝓝 p]
        fun r => g r • W D₀ r := by
      filter_upwards [x.open_source.mem_nhds hp] with r hr
      exact ih D₀ I r hr
    have hg : DifferentiableAt ℝ g p :=
      ((A.contDiffAt_linkChartVector hp 1 (I 0)).inner ℝ
        (A.contDiffAt_linkChartVector hp 1 (I 1))).differentiableAt (by norm_num)
    have hW : DifferentiableAt ℝ (W D₀) p :=
      ((A.contDiffOn_linkChartJet hsphere u i j D₀ 1).contDiffAt
        (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
    have hproj : χ (W D₀ p) = W D₀ p :=
      Submodule.starProjection_eq_self_iff.mpr (linkChartJet_mem_sphericalNormalFiber x u.val p j D₀)
    have hderiv : χ (chartPartial a (fun r => linkTensorChartJet x T j r S) p) =
        g p • χ (chartPartial a (W D₀) p) + chartPartial a g p • W D₀ p := by
      rw [chartPartial_congr_eventuallyEq he a, chartPartial_smul hW hg a,
        map_add, map_smul, map_smul, hproj]
    have hsum : (∑ b : Fin (2 + j), ∑ c : Fin l, linkChristoffel x p a (S b) c •
        linkTensorChartJet x T j p (Function.update S b c)) =
          g p • (∑ b : Fin j, ∑ c : Fin l, linkChristoffel x p a (D₀ b) c •
            W (Function.update D₀ b c) p) + chartPartial a g p • W D₀ p := by
      rw [← Fintype.sum_equiv (linkMetricSlotEquiv j) _ _ (fun _ => rfl), Fintype.sum_sum_type]
      apply congrArg₂ (· + ·)
      · simp only [S, linkMetricJetArgs_inl, update_linkMetricJetArgs_inl]
        simp_rw [show ∀ D', linkTensorChartJet x T j p (linkMetricJetArgs D' I) =
          g p • W D' p from fun D' => ih D' I p hp, Finset.smul_sum, smul_comm (g p)]
      · simp only [S, linkMetricJetArgs_inr, update_linkMetricJetArgs_inr]
        simp_rw [show ∀ I', linkTensorChartJet x T j p (linkMetricJetArgs D₀ I') =
          linkChartMetric x p (I' 0) (I' 1) • W D₀ p from fun I' =>
            ih D₀ I' p hp, smul_smul]
        rw [chartPartial_metric_eq_sum_update A hp a I, Finset.sum_smul]
        simp_rw [Finset.sum_smul]
        rfl
    simp only [linkTensorChartJet, linkMetricJetArgs_head, linkMetricJetArgs_succ]
    change χ (chartPartial a (fun r => linkTensorChartJet x T j r S) p) -
      (∑ b : Fin (2 + j), ∑ c : Fin l, linkChristoffel x p a (S b) c •
        linkTensorChartJet x T j p (Function.update S b c)) = _
    rw [hderiv, hsum]
    change (g p • χ (chartPartial a (W D₀) p) + chartPartial a g p • W D₀ p) -
      (g p • (∑ b : Fin j, ∑ c : Fin l, linkChristoffel x p a (D₀ b) c •
        W (Function.update D₀ b c) p) + chartPartial a g p • W D₀ p) =
      g p • (χ (chartPartial a (W D₀) p) -
        ∑ b : Fin j, ∑ c : Fin l, linkChristoffel x p a (D₀ b) c •
          W (Function.update D₀ b c) p)
    rw [smul_sub]
    abel

end

end Schauder
