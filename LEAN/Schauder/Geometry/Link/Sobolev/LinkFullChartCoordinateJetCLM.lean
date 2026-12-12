import Mathlib.Analysis.Normed.Operator.Extend
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
import Schauder.Geometry.Link.Sobolev.LinkAllOrderFrameJetChartSourceL2
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

set_option maxHeartbeats 800000 in
/-- A single unweighted coordinate jet extends to the completion on a compact chart piece. -/
theorem LinkAtlas.exists_fullChartCoordinateJetCLM {l d s j : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hj : j ≤ s) (i : Fin A.count) (I : Fin j → Fin l)
    (K : Set (Vec l)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ T : LinkSobolev A s →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict K),
      ∀ (v : LinkSobolev A s) (u : SmoothNormalSection A),
        (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
          (v.val t) p = weightedJetComponent A u t p) →
        ∀ᵐ p ∂((volume : Measure (Vec l)).restrict K),
          (T v) p = linkChartJet (A.param i) u.val j p I := by
  classical
  let V := LinkJetL2 A s
  let μ := (volume : Measure (Vec l)).restrict K
  let W := Lp (Vec d) 2 μ
  let Rep (x : V) (u : SmoothNormalSection A) : Prop :=
    ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (x t) p = weightedJetComponent A u t p
  let Q (u : SmoothNormalSection A) (p : Vec l) :=
    linkChartJet (A.param i) u.val j p I
  obtain ⟨C, hbound⟩ :=
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere hj i K hK hKi I
  have hfinite (x : V) : (C : ℝ≥0∞) * ENNReal.ofReal ‖x‖ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hmem (x : V) (u : SmoothNormalSection A) (hu : Rep x u) : MemLp (Q u) 2 μ := by
    have hle : eLpNorm (Q u) 2 μ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖x‖ := by
      simpa only [Q, μ] using hbound u x hu
    exact hle.trans_lt (lt_top_iff_ne_top.mpr (hfinite x))
  let cls (x : V) (u : SmoothNormalSection A) (hu : Rep x u) : W :=
    (hmem x u hu).toLp (Q u)
  have hcls (x : V) (u : SmoothNormalSection A) (hu : Rep x u) :
      ∀ᵐ p ∂μ, (cls x u hu) p = Q u p :=
    MemLp.coeFn_toLp (hmem x u hu)
  have hnorm (x : V) (u : SmoothNormalSection A) (hu : Rep x u) :
      ‖cls x u hu‖ ≤ (C : ℝ) * ‖x‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hcls x u hu)]
    have h := ENNReal.toReal_mono (hfinite x) (hbound u x hu)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg x)] using h
  let combine (a b : ℝ) (u v : SmoothNormalSection A) : SmoothNormalSection A := by
    refine ⟨fun θ => a • u.val θ + b • v.val θ, ?_⟩
    intro m n
    exact ((u.property m n).const_smul a).add ((v.property m n).const_smul b)
  have hrep (a b : ℝ) (x y : V) (u v : SmoothNormalSection A)
      (hu : Rep x u) (hv : Rep y v) : Rep (a • x + b • y) (combine a b u v) := by
    intro t
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (a • x t) (b • y t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul b (y t), hu t, hv t] with p hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hadd, ha, hb, hpu, hpv]
    exact (weightedJetComponent_linear_combination A hsphere u v (combine a b u v)
      a b (fun _ => rfl) t p).symm
  have hQ (a b : ℝ) (u v : SmoothNormalSection A) :
      ∀ᵐ p ∂μ, Q (combine a b u v) p = a • Q u p + b • Q v p := by
    let U := (A.param i).source
    have hd (z : SmoothNormalSection A) (n : ℕ) (J : Fin n → Fin l) :
        DifferentiableOn ℝ (fun p => linkChartJet (A.param i) z.val n p J) U :=
      (A.contDiffOn_linkChartJet hsphere z i n J 1).differentiableOn one_ne_zero
    have hjet (n : ℕ) : ∀ p ∈ U, ∀ J : Fin n → Fin l,
        linkChartJet (A.param i) (combine a b u v).val n p J =
          a • linkChartJet (A.param i) u.val n p J +
            b • linkChartJet (A.param i) v.val n p J := by
      induction n with
      | zero =>
        intro p _ J
        simp only [linkChartJet, combine, Submodule.coe_add, Submodule.coe_smul]
      | succ n ih =>
        exact linkChartJet_succ_linear_combination (A.param i) u.val v.val
          (combine a b u v).val a b (A.param i).open_source (hd u n) (hd v n) ih
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l))) hK.measurableSet]
      with p hp
    exact hjet j p (hKi hp) I
  have hlinear (a b : ℝ) (x y : V) (u v : SmoothNormalSection A)
      (hu : Rep x u) (hv : Rep y v) :
      cls (a • x + b • y) (combine a b u v) (hrep a b x y u v hu hv) =
        a • cls x u hu + b • cls y v hv := by
    apply Lp.ext
    filter_upwards [hcls _ _ (hrep a b x y u v hu hv), hQ a b u v,
      Lp.coeFn_add (a • cls x u hu) (b • cls y v hv),
      Lp.coeFn_smul a (cls x u hu), Lp.coeFn_smul b (cls y v hv),
      hcls x u hu, hcls y v hv] with p hcomb hjet hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hcomb, hjet, hadd, ha, hb, hpu, hpv]
  have hindep (x : V) (u v : SmoothNormalSection A) (hu : Rep x u) (hv : Rep x v) :
      cls x u hu = cls x v hv := by
    let z := cls ((1 : ℝ) • x + (-1 : ℝ) • x) (combine 1 (-1) u v)
      (hrep 1 (-1) x x u v hu hv)
    have hzle : ‖z‖ ≤ 0 := by
      have h := hnorm _ _ (hrep 1 (-1) x x u v hu hv)
      simpa only [one_smul, neg_smul, add_neg_cancel, norm_zero, mul_zero] using h
    have hz : z = 0 := norm_eq_zero.mp (le_antisymm hzle (norm_nonneg z))
    have hdiff : z = cls x u hu - cls x v hv := by
      simpa only [one_smul, neg_smul, sub_eq_add_neg] using hlinear 1 (-1) x x u v hu hv
    exact sub_eq_zero.mp (hdiff.symm.trans hz)

  let S : Submodule ℝ V := Submodule.span ℝ (smoothLinkJets A s)
  have hspan : (S : Set V) = smoothLinkJets A s := span_smoothLinkJets_eq A hsphere s
  have hsmooth (x : S) : ∃ u : SmoothNormalSection A, Rep x.val u := by
    have hx : x.val ∈ (S : Set V) := x.property
    rw [hspan] at hx
    exact hx
  let u₀ (x : S) := Classical.choose (hsmooth x)
  have hu₀ (x : S) : Rep x.val (u₀ x) := Classical.choose_spec (hsmooth x)
  let f (x : S) : W := cls x.val (u₀ x) (hu₀ x)
  have hf (x : S) (u : SmoothNormalSection A) (hu : Rep x.val u) :
      f x = cls x.val u hu :=
    hindep x.val (u₀ x) u (hu₀ x) hu
  have hflinear (a b : ℝ) (x y : S) :
      f (a • x + b • y) = a • f x + b • f y := by
    exact (hf (a • x + b • y) (combine a b (u₀ x) (u₀ y))
      (hrep a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))).trans
        (hlinear a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))
  let F₀ : S →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun x y => by simpa only [one_smul] using hflinear 1 1 x y
      map_smul' := fun a x => by
        change f (a • x) = a • f x
        simpa only [zero_smul, add_zero] using hflinear a 0 x x }
  let F : S →L[ℝ] W :=
    F₀.mkContinuous (C : ℝ) (fun x => hnorm x.val (u₀ x) (hu₀ x))

  let e₀ : S →ₗ[ℝ] LinkSobolev A s :=
    { toFun := fun x => ⟨x.val, by
        have hx : x.val ∈ closure (S : Set V) := subset_closure x.property
        first
        | exact hx
        | simpa only [hspan] using hx⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let e : S →L[ℝ] LinkSobolev A s := e₀.mkContinuous 1 (fun x => by
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul])
  have he : Isometry e := fun _ _ => rfl
  have hdense : DenseRange e := by
    intro v
    have hv : v.val ∈ closure (S : Set V) := by
      first
      | exact v.property
      | rw [hspan]
        exact v.property
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    first
    | exact hdist
    | exact (dist_comm _ _).trans_lt hdist
  let T : LinkSobolev A s →L[ℝ] W := F.extend e
  have hT (x : S) : T (e x) = F x := by
    first
    | exact F.extend_eq e hdense he.isUniformInducing x
    | exact F.extend_eq e hdense he.isInducing x
    | apply ContinuousLinearMap.extend_eq <;>
        first
        | exact hdense
        | exact he.isUniformInducing
        | exact he.isInducing
        | exact he
  refine ⟨T, ?_⟩
  intro v u hv
  let x : S := ⟨v.val, by
    change v.val ∈ (S : Set V)
    rw [hspan]
    exact ⟨u, hv⟩⟩
  have hex : e x = v := Subtype.ext rfl
  have hvalue : T v = cls x.val u hv := by
    calc
      T v = T (e x) := congrArg (fun y => T y) hex.symm
      _ = F x := hT x
      _ = cls x.val u hv := hf x u hv
  change ∀ᵐ p ∂μ, (T v) p = Q u p
  rw [hvalue]
  exact hcls x.val u hv

end

end Schauder
