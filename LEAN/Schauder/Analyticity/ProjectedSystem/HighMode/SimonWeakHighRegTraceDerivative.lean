import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTrace

/-! # Covariant differentiation of the metric trace -/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private linkMetricJetArgs_zero linkMetricJetArgs_head linkMetricJetArgs_succ
  update_linkMetricJetArgs_inl update_linkMetricJetArgs_inr from Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetricCoordinate

open private contractSecondForm contractSecondForm_connection from Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-- Ordinary differentiation of the inverse metric contributes precisely the
two Christoffel corrections for the contracted slots, with the sign of a
covariant derivative. -/
private theorem chartPartial_trace (i : Fin A.count) {p : Vec l}
    (hp : p ∈ (A.param i).source) (c : Fin l) (B : Fin l → Fin l → Vec l → Vec d)
    (hB : ∀ a b, DifferentiableAt ℝ (B a b) p)
    (hfix : ∀ a b, B a b p ∈ sphericalNormalFiber Γ (A.param i p)) :
    let H (q : Vec l) := (linkChartMetric (A.param i) q)⁻¹
    let C : Matrix (Fin l) (Fin l) ℝ := fun a j => linkChristoffel (A.param i) p c a j
    let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
    P (chartPartial c (fun q => ∑ a, ∑ b, H q a b • B a b q) p) =
      ∑ a, ∑ b, H p a b • (P (chartPartial c (B a b) p) -
        ((∑ j, C a j • B j b p) + ∑ j, C b j • B a j p)) := by
  intro H C P
  have hH (a b : Fin l) : DifferentiableAt ℝ (fun q => H q a b) p :=
    (A.contDiffAt_chartMetric_inv hp 1 a b).differentiableAt (by norm_num)
  have hP (a b : Fin l) : P (B a b p) = B a b p :=
    Submodule.starProjection_eq_self_iff.mpr (hfix a b)
  have hInv : (fun a b => chartPartial c (fun q => H q a b) p) =
      -(H p * C + Cᵀ * H p) := A.chartPartial_inverse_metric hp c
  have hCoeff (a b : Fin l) : chartPartial c (fun q => H q a b) p =
      -((H p * C + Cᵀ * H p) a b) := congrFun (congrFun hInv a) b
  have hd (a : Fin l) : chartPartial c (fun q => ∑ b, H q a b • B a b q) p =
      ∑ b, chartPartial c (fun q => H q a b • B a b q) p :=
    chartPartial_sum (fun b => (hH a b).smul (hB a b)) c
  rw [chartPartial_sum (f := fun a q => ∑ b, H q a b • B a b q)
    (fun a => (HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((hH a b).smul (hB a b)).hasFDerivAt).differentiableAt) c]
  simp only [hd,chartPartial_smul (hB _ _) (hH _ _) c,map_sum,map_add,map_smul,hP,hCoeff,
    neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib,map_neg,smul_sub,Finset.sum_sub_distrib]
  change contractSecondForm (H p) (fun a b => P (chartPartial c (B a b) p)) +
      -contractSecondForm (H p * C + Cᵀ * H p) (fun a b => B a b p) =
    contractSecondForm (H p) (fun a b => P (chartPartial c (B a b) p)) -
      contractSecondForm (H p) (fun a b => (∑ j, C a j • B j b p) + ∑ j, C b j • B a j p)
  rw [contractSecondForm_connection,sub_eq_add_neg]

private theorem sum_two_slots {α V : Type*} [Fintype α] [AddCommMonoid V]
    (f : (Fin 2 → α) → V) :
    ∑ I, f I = ∑ u, ∑ v, f ![u,v] := by
  let g (uv : α × α) := f ((finTwoArrowEquiv α).symm uv)
  change _ = ∑ u, ∑ v, g (u,v)
  rw [← Fintype.sum_prod_type g]
  exact Fintype.sum_equiv (finTwoArrowEquiv α) _ _ (fun I => congrArg f ((finTwoArrowEquiv α).symm_apply_apply I).symm)

private def traceRows (M : Matrix (Fin l) (Fin l) ℝ) :
    (Fin l → Fin l → Vec d) →ₗ[ℝ] Vec d where
  toFun f := ∑ u, ∑ v, M u v • f u v
  map_add' f g := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

/-- The inverse-metric trace of a tensor commutes with each iterated covariant
derivative. The result contracts the last two tensor slots, leaving the order
of all derivative slots intact. -/
theorem linkChartJet_traceLinkTensor (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ 2) (i : Fin A.count)
    (hT : ∀ (a : ℕ) (I : Fin 2 → Fin l),
      ContDiffOn ℝ a (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (j : ℕ) (D : Fin j → Fin l) (p : Vec l) (hp : p ∈ (A.param i).source) :
    linkChartJet (A.param i) (traceLinkTensor T) j p D =
      traceRows (linkChartMetric (A.param i) p)⁻¹
        (fun u v => linkTensorChartJet (A.param i) T j p (linkMetricJetArgs D ![u,v])) := by
  classical
  induction j generalizing p with
  | zero =>
    change (traceLinkTensor T (A.param i p)).val = _
    rw [traceLinkTensor_eq_chart A T hp, sum_two_slots]
    simp only [traceRows, LinearMap.coe_mk, AddHom.coe_mk,linkMetricJetArgs_zero,linkTensorChartJet]
    rfl
  | succ j ih =>
    let x := A.param i
    let a := D 0
    let D₀ : Fin j → Fin l := fun t => D t.succ
    let S (u v : Fin l) := linkMetricJetArgs D₀ ![u,v]
    let B (D' : Fin j → Fin l) (u v : Fin l) (q : Vec l) :=
      linkTensorChartJet x T j q (linkMetricJetArgs D' ![u,v])
    let H (q : Vec l) := (linkChartMetric x q)⁻¹
    let L := traceRows (d := d) (H p)
    let P := (sphericalNormalFiber Γ (x p)).starProjection
    let C (u v : Fin l) := linkChristoffel x p a u v
    let B' (u v : Fin l) := P (chartPartial a (B D₀ u v) p) -
      ((∑ c, C u c • B D₀ c v p) + ∑ c, C v c • B D₀ u c p)
    let G (D' : Fin j → Fin l) (u v : Fin l) := B D' u v p
    let W : Fin l → Fin l → Vec d := ∑ t : Fin j, ∑ c : Fin l, C (D₀ t) c • G (Function.update D₀ t c)
    have hloc : (fun q => linkChartJet x (traceLinkTensor T) j q D₀) =ᶠ[𝓝 p]
        fun q => ∑ u, ∑ v, H q u v • B D₀ u v q := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact ih D₀ q hq
    have hd : P (chartPartial a (fun q => linkChartJet x (traceLinkTensor T) j q D₀) p) = L B' := by
      rw [chartPartial_congr_eventuallyEq hloc]
      exact chartPartial_trace A i hp a (B D₀)
        (fun u v => ((contDiffOn_linkTensorChartJet A hs T i hT j _ 1).contDiffAt
          (x.open_source.mem_nhds hp)).differentiableAt (by norm_num))
        (fun u v => linkTensorChartJet_mem_normal x T p j _)
    have hW : (∑ t : Fin j, ∑ c, C (D₀ t) c • linkChartJet x (traceLinkTensor T) j p (Function.update D₀ t c)) =
        L W := by
      simp only [W,map_sum,map_smul]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
        congrArg (_ • ·) (ih (Function.update D₀ t c) p hp)
    have hupdate₀ (u v c : Fin l) : Function.update ![u,v] 0 c = ![c,v] := by
      funext t
      fin_cases t <;> simp
    have hupdate₁ (u v c : Fin l) : Function.update ![u,v] 1 c = ![u,c] := by
      funext t
      fin_cases t <;> simp
    have he : (fun u v => linkTensorChartJet x T (j+1) p (linkMetricJetArgs D ![u,v])) = B' - W := by
      funext u v
      have hsum : (∑ t : Fin (2+j), ∑ c, C (S u v t) c •
          linkTensorChartJet x T j p (Function.update (S u v) t c)) =
          W u v + ((∑ c, C u c • B D₀ c v p) + ∑ c, C v c • B D₀ u c p) := by
        rw [← Fintype.sum_equiv (linkMetricSlotEquiv j) _ _ (fun _ => rfl), Fintype.sum_sum_type]
        apply congrArg₂ (· + ·)
        · simp only [S,linkMetricJetArgs_inl,update_linkMetricJetArgs_inl,W,Finset.sum_apply,Pi.smul_apply,G,B]
        · simp only [S,linkMetricJetArgs_inr,update_linkMetricJetArgs_inr,Fin.sum_univ_two,hupdate₀,hupdate₁]
          rfl
      simp only [linkTensorChartJet,linkMetricJetArgs_head,linkMetricJetArgs_succ]
      change P (chartPartial a (B D₀ u v) p) - (∑ t : Fin (2+j), ∑ c, C (S u v t) c •
        linkTensorChartJet x T j p (Function.update (S u v) t c)) = B' u v - W u v
      rw [hsum]
      dsimp only [B']
      abel
    change P (chartPartial a (fun q => linkChartJet x (traceLinkTensor T) j q D₀) p) -
      (∑ t : Fin j, ∑ c, C (D₀ t) c • linkChartJet x (traceLinkTensor T) j p (Function.update D₀ t c)) =
      L (fun u v => linkTensorChartJet x T (j+1) p (linkMetricJetArgs D ![u,v]))
    rw [hd,hW,he,map_sub]

end
end Schauder.Analyticity
