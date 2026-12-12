import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent
import Schauder.Geometry.Sphere.Jets.HmAllOrderTangentChartJetSmooth

/-! Transition of the covariant tangent jets of the harmonic-map sphere. -/

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

open private allJet_sum_empty allJet_sum_succ allJet_prod_factor allJet_reindex_update
  allJet_fderiv_prod allJet_hasFDerivAt_sum allJet_map_coordinates allJet_cons_weight
  from Schauder.Geometry.Link.Jets.LinkAllOrderChartJetTransition
open private projectedChartCoeff_transition
  from Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetOverlap
open private continuousAt_projectedChartCoeff continuousAt_finset_sum_frameJet
  continuousAt_finset_prod_frameJet from Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent

noncomputable section

private def hmTangentProjectionLM (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun := hmTangentProjection θ
  map_add' u v := by
    simp only [hmTangentProjection, inner_add_left, add_smul]
    abel
  map_smul' a u := by
    change hmTangentProjection θ (a • u) = a • hmTangentProjection θ u
    simp only [hmTangentProjection, real_inner_smul_left, mul_smul, smul_sub]

private theorem hmTangentProjectionLM_fix (θ : hmSphere) {w : Vec 3}
    (hw : ⟪w, θ.val⟫_ℝ = 0) : hmTangentProjectionLM θ w = w := by
  change w - ⟪w, θ.val⟫_ℝ • θ.val = w
  rw [hw, zero_smul, sub_zero]

private theorem inner_hmTangentProjection_radial (θ : hmSphere) (w : Vec 3) :
    ⟪hmTangentProjection θ w, θ.val⟫_ℝ = 0 := by
  have hnorm : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  rw [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, sub_self]

theorem hmChartJet_inner_radial (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (k : ℕ) (p : Vec 2) (I : Fin k → Fin 2) :
    ⟪hmChartJet x u k p I, (x p).val⟫_ℝ = 0 := by
  induction k with
  | zero => exact htan (x p)
  | succ k ih =>
    simp only [hmChartJet, inner_sub_left, inner_hmTangentProjection_radial, sum_inner,
      real_inner_smul_left, ih, mul_zero, Finset.sum_const_zero, sub_zero]

private theorem hmChartJet_cons (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (q : Vec 2) (k : ℕ) (r : Fin 2) (J : Fin k → Fin 2) :
    hmChartJet x u (k + 1) q (Fin.cons r J) =
      hmTangentProjectionLM (x q) (chartPartial r (fun z => hmChartJet x u k z J) q) -
        ∑ b : Fin k, ∑ t : Fin 2, linkChristoffel x q r (J b) t •
          hmChartJet x u k q (Function.update J b t) := by
  simp only [hmChartJet, Fin.cons_zero, Fin.cons_succ]
  rfl

set_option maxHeartbeats 1200000 in
theorem LinkAtlas.hmChartJet_transition
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source)
    (i j : Fin A.count) {p q : Vec 2}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (k : ℕ) (I : Fin k → Fin 2) :
    let τ : Vec 2 → Vec 2 := fun x => (A.param j).symm ((A.param i) x)
    hmChartJet (A.param i) u k p I =
      ∑ J : Fin k → Fin 2, (∏ a : Fin k, (chartPartial (I a) τ p) (J a)) •
        hmChartJet (A.param j) u k q J := by
  classical
  induction k generalizing p q with
  | zero =>
    intro τ
    rw [allJet_sum_empty]
    change u ((A.param i) p) =
      (∏ a : Fin 0, (chartPartial (I a) τ p) ((fun b => Fin.elim0 b) a)) •
        u ((A.param j) q)
    simpa only [Fin.prod_univ_zero, one_smul] using
      congrArg u h
  | succ k ih =>
    intro τ
    let x := A.param i
    let y := A.param j
    let a := I 0
    let T : Fin k → Fin 2 := fun b => I b.succ
    let F (J : Fin k → Fin 2) (z : Vec 2) := hmChartJet x u k z J
    let G (J : Fin k → Fin 2) (z : Vec 2) := hmChartJet y u k z J
    let P := hmTangentProjectionLM (x p)
    let M (m : Fin 2) (z : Vec 2) (s : Fin 2) := (chartPartial m τ z) s
    let X (m s : Fin 2) := M m p s
    let W (L J : Fin k → Fin 2) (z : Vec 2) := ∏ b : Fin k, M (L b) z (J b)
    let O (b : Fin k) (J : Fin k → Fin 2) :=
      ∏ c ∈ Finset.univ.erase b, X (T c) (J c)
    let D (b : Fin k) (s : Fin 2) := (chartPartial a (chartPartial (T b) τ) p) s
    let C (b : Fin k) (m : Fin 2) := linkChristoffel x p a (T b) m
    let K (r s t : Fin 2) := linkChristoffel y q r s t
    have htgt : x p ∈ y.target := by
      rw [show x p = y q from h]
      exact y.map_source hq
    have hτ : τ p = q := by
      change y.symm (x p) = q
      rw [show x p = y q from h, y.left_inv hq]
    have hP : hmTangentProjectionLM (y q) = P :=
      congrArg hmTangentProjectionLM h.symm
    have hgerm : F T =ᶠ[𝓝 p] fun z => ∑ J, W T J z • G J (τ z) := by
      have hxnear : ∀ᶠ z in 𝓝 p, z ∈ x.source := x.open_source.mem_nhds hp
      have hynear : ∀ᶠ z in 𝓝 p, x z ∈ y.target :=
        x.continuousAt hp (y.open_target.mem_nhds htgt)
      filter_upwards [hxnear, hynear] with z hz hy
      exact ih (p := z) (q := τ z) hz (y.map_target hy) (y.right_inv hy).symm T
    have hpoint (L : Fin k → Fin 2) : F L p = ∑ J, W L J p • G J q :=
      ih (p := p) (q := q) hp hq h L

    -- Differentiate the induction equality on the overlap.
    let e : Vec 2 := EuclideanSpace.single a 1
    have ht : ContDiffAt ℝ 2 τ p := A.contDiffAt_transition hp htgt 2
    have ht' : DifferentiableAt ℝ τ p := ht.differentiableAt (by norm_num)
    have hDt : DifferentiableAt ℝ (fderiv ℝ τ) p :=
      (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hentry (m s : Fin 2) : DifferentiableAt ℝ (fun z => M m z s) p ∧
        fderiv ℝ (fun z => M m z s) p e = (chartPartial a (chartPartial m τ) p) s := by
      have hm : DifferentiableAt ℝ (chartPartial m τ) p :=
        (hDt.hasFDerivAt.clm_apply
          (hasFDerivAt_const (x := p) (EuclideanSpace.single m 1 : Vec 2))).differentiableAt
      let L : Vec 2 →ₗ[ℝ] ℝ :=
        { toFun := fun v => v s
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Lc := L.toContinuousLinearMap
      have hd : HasFDerivAt (fun z => M m z s)
          (Lc.comp (fderiv ℝ (chartPartial m τ) p)) p :=
        Lc.hasFDerivAt.comp p hm.hasFDerivAt
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.fderiv]
      rfl
    have hweight (J : Fin k → Fin 2) : DifferentiableAt ℝ (W T J) p ∧
        fderiv ℝ (W T J) p e = ∑ b, O b J * D b (J b) := by
      obtain ⟨hd, hd'⟩ := allJet_fderiv_prod (p := p) (e := e) Finset.univ
        (fun b z => M (T b) z (J b)) (fun b _ => (hentry (T b) (J b)).1)
      refine ⟨hd, hd'.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(hentry (T b) (J b)).2]
    have hcomp (J : Fin k → Fin 2) :
        HasFDerivAt (fun z => G J (τ z))
          ((fderiv ℝ (G J) q).comp (fderiv ℝ τ p)) p := by
      have hg : DifferentiableAt ℝ (G J) q :=
        ((A.contDiffOn_hmChartJet u hsmooth j k 1 J).contDiffAt
          (y.open_source.mem_nhds hq)).differentiableAt (by norm_num)
      have hgτ : HasFDerivAt (G J) (fderiv ℝ (G J) q) (τ p) := by
        rw [hτ]
        exact hg.hasFDerivAt
      exact hgτ.comp p ht'.hasFDerivAt
    have hterm (J : Fin k → Fin 2) := (hweight J).1.hasFDerivAt.smul (hcomp J)
    have hsum := allJet_hasFDerivAt_sum (p := p) Finset.univ
      (fun J z => W T J z • G J (τ z))
      (fun J => fderiv ℝ (fun z => W T J z • G J (τ z)) p)
      (fun J _ => (hterm J).differentiableAt.hasFDerivAt)
    have hraw : chartPartial a (F T) p =
        ∑ J, ((∑ b, O b J * D b (J b)) • G J q +
          W T J p • (∑ r : Fin 2, X a r • chartPartial r (G J) q)) := by
      change fderiv ℝ (F T) p e = _
      rw [(hsum.congr_of_eventuallyEq hgerm).fderiv, sum_apply]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hchain : fderiv ℝ (G J) q (fderiv ℝ τ p e) =
          ∑ r : Fin 2, X a r • chartPartial r (G J) q :=
        allJet_map_coordinates (fderiv ℝ (G J) q) (chartPartial a τ p)
      have hd := (hterm J).fderiv
      change fderiv ℝ (fun z => W T J z • G J (τ z)) p = _ at hd
      rw [hd]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hτ,
        (hweight J).2, hchain]
      exact add_comm _ _

    -- Collect all terms with a specified output slot.
    let slot (b : Fin k) (f : Fin 2 → ℝ) : Vec 3 :=
      ∑ J, (O b J * f (J b)) • G J q
    let H : Vec 3 := ∑ b, slot b (D b)
    let L : Vec 3 := ∑ b, slot b (fun t => ∑ m : Fin 2, C b m * X m t)
    let R : Vec 3 := ∑ b, slot b
      (fun t => ∑ r : Fin 2, ∑ s : Fin 2, X a r * X (T b) s * K r s t)
    let E : Vec 3 := ∑ r : Fin 2, ∑ J,
      (X a r * W T J p) • P (chartPartial r (G J) q)
    have hfix (J : Fin k → Fin 2) : P (G J q) = G J q := by
      rw [← hP]
      exact hmTangentProjectionLM_fix _ (hmChartJet_inner_radial y u htan k q J)
    have hproject : P (chartPartial a (F T) p) = H + E := by
      rw [hraw]
      have hmul (J : Fin k → Fin 2) (r : Fin 2) :
          W T J p * X a r = X a r * W T J p := mul_comm _ _
      simp only [map_sum, map_add, map_smul, hfix, Finset.sum_add_distrib,
        Finset.sum_smul, Finset.smul_sum, smul_smul, hmul, H, slot, E]
      congr 1 <;> exact Finset.sum_comm
    have hcoeff (b : Fin k) (t : Fin 2) :
        D b t + (∑ r : Fin 2, ∑ s : Fin 2, X a r * X (T b) s * K r s t) =
          ∑ m : Fin 2, C b m * X m t :=
      A.linkChristoffel_transition i j hp hq h a (T b) t
    have hLHR : L = H + R := by
      simp only [L, ← hcoeff, slot, mul_add, add_smul, Finset.sum_add_distrib, H, R]

    have hO (b : Fin k) (J : Fin k → Fin 2) (s : Fin 2) :
        O b (Function.update J b s) = O b J := by
      apply Finset.prod_congr rfl
      intro c hc
      rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
    have hfactor (b : Fin k) (J : Fin k → Fin 2) :
        W T J p = O b J * X (T b) (J b) :=
      allJet_prod_factor (fun c => X (T c) (J c)) b
    have hupdate (b : Fin k) (m : Fin 2) (J : Fin k → Fin 2) :
        W (Function.update T b m) J p = O b J * X m (J b) := by
      change (∏ c : Fin k, X (Function.update T b m c) (J c)) = _
      rw [allJet_prod_factor _ b, Function.update_self]
      apply congrArg (· * X m (J b))
      apply Finset.prod_congr rfl
      intro c hc
      rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
    have hleft :
        (∑ b : Fin k, ∑ m : Fin 2, C b m • F (Function.update T b m) p) = L := calc
      _ = ∑ b : Fin k, ∑ m : Fin 2, ∑ J,
          (C b m * W (Function.update T b m) J p) • G J q := by
        simp only [hpoint, Finset.smul_sum, smul_smul]
      _ = ∑ b : Fin k, ∑ J, ∑ m : Fin 2,
          (O b J * (C b m * X m (J b))) • G J q := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun m _ => ?_
        rw [hupdate]
        exact congrArg (fun t : ℝ => t • G J q) (mul_left_comm _ _ _)
      _ = L := by simp only [L, slot, Finset.mul_sum, Finset.sum_smul]

    have hrightCorrection :
        (∑ r : Fin 2, ∑ J : Fin k → Fin 2, ∑ b : Fin k, ∑ t : Fin 2,
          ((X a r * W T J p) * K r (J b) t) • G (Function.update J b t) q) = R := calc
      _ = ∑ r : Fin 2, ∑ b : Fin k, ∑ J : Fin k → Fin 2, ∑ t : Fin 2,
          (O b J * (X a r * X (T b) (J b)) * K r (J b) t) •
            G (Function.update J b t) q := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun J _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [hfactor b J, mul_left_comm (X a r)]
      _ = ∑ r : Fin 2, ∑ b : Fin k,
          slot b (fun t => ∑ s : Fin 2, X a r * X (T b) s * K r s t) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ =>
          allJet_reindex_update b (O b) (hO b)
            (fun s => X a r * X (T b) s) (K r) (fun J => G J q)
      _ = ∑ b : Fin k, ∑ r : Fin 2,
          slot b (fun t => ∑ s : Fin 2, X a r * X (T b) s * K r s t) :=
        Finset.sum_comm
      _ = R := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [slot, Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_comm
    have hrecj (r : Fin 2) (J : Fin k → Fin 2) :
        hmChartJet y u (k + 1) q (Fin.cons r J) =
          P (chartPartial r (G J) q) -
            ∑ b : Fin k, ∑ t : Fin 2, K r (J b) t • G (Function.update J b t) q := by
      rw [hmChartJet_cons y u q k r J, hP]
    have hright :
        (∑ r : Fin 2, ∑ J : Fin k → Fin 2,
          (X a r * W T J p) • hmChartJet y u (k + 1) q (Fin.cons r J)) =
          E - R := by
      simp only [hrecj, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      change E - _ = E - R
      rw [hrightCorrection]
    conv_rhs => rw [allJet_sum_succ]
    calc
      _ = P (chartPartial a (F T) p) -
          ∑ b : Fin k, ∑ m : Fin 2, C b m • F (Function.update T b m) p := rfl
      _ = E - R := by
        rw [hproject, hleft, hLHR]
        abel
      _ = ∑ r : Fin 2, ∑ J : Fin k → Fin 2,
          (X a r * W T J p) • hmChartJet y u (k + 1) q (Fin.cons r J) :=
        hright.symm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun J _ => ?_
        exact congrArg
          (fun c : ℝ => c • hmChartJet y u (k + 1) q (Fin.cons r J))
          (allJet_cons_weight (fun m s => X m s) I r J).symm


/-- Evaluate a tangent jet on the projected ambient frame. -/
def hmTangentFrameJet (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (k : ℕ) (a : Fin k → Fin 3) (p : Vec 2) : Vec 3 :=
  ∑ I : Fin k → Fin 2, (∏ j : Fin k, projectedChartCoeff x p (I j) (a j)) •
    hmChartJet x u k p I

theorem LinkAtlas.hmTangentFrameJet_eq_on_overlap
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source)
    (i j : Fin A.count) {p q : Vec 2}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (k : ℕ) (a : Fin k → Fin 3) :
    hmTangentFrameJet (A.param i) u k a p = hmTangentFrameJet (A.param j) u k a q := by
  classical
  let τ : Vec 2 → Vec 2 := fun z => (A.param j).symm ((A.param i) z)
  let C (b : Fin k) (r : Fin 2) := projectedChartCoeff (A.param i) p r (a b)
  let B (b : Fin k) (s : Fin 2) := projectedChartCoeff (A.param j) q s (a b)
  let M (r s : Fin 2) := (chartPartial r τ p) s
  let G (J : Fin k → Fin 2) := hmChartJet (A.param j) u k q J
  have htransition (I : Fin k → Fin 2) :
      hmChartJet (A.param i) u k p I =
        ∑ J : Fin k → Fin 2, (∏ b : Fin k, M (I b) (J b)) • G J :=
    A.hmChartJet_transition u htan hsmooth i j hp hq h k I
  have hslot (b : Fin k) (s : Fin 2) : (∑ r : Fin 2, C b r * M r s) = B b s :=
    projectedChartCoeff_transition A i j hp hq h (a b) s
  have hweights (J : Fin k → Fin 2) :
      (∑ I : Fin k → Fin 2, ∏ b : Fin k, C b (I b) * M (I b) (J b)) =
        ∏ b : Fin k, B b (J b) := calc
    _ = ∏ b : Fin k, ∑ r : Fin 2, C b r * M r (J b) := by
      let f (b : Fin k) (r : Fin 2) := C b r * M r (J b)
      change (∑ I : Fin k → Fin 2, ∏ b : Fin k, f b (I b)) =
        ∏ b : Fin k, ∑ r : Fin 2, f b r
      exact (Fintype.prod_sum f).symm
    _ = _ := Finset.prod_congr rfl fun b _ => hslot b (J b)
  change (∑ I : Fin k → Fin 2, (∏ b : Fin k, C b (I b)) •
    hmChartJet (A.param i) u k p I) =
      ∑ J : Fin k → Fin 2, (∏ b : Fin k, B b (J b)) • G J
  calc
    _ = ∑ I : Fin k → Fin 2, ∑ J : Fin k → Fin 2,
        (∏ b : Fin k, C b (I b) * M (I b) (J b)) • G J := by
      simp only [htransition, Finset.smul_sum, smul_smul, Finset.prod_mul_distrib]
    _ = ∑ J : Fin k → Fin 2, ∑ I : Fin k → Fin 2,
        (∏ b : Fin k, C b (I b) * M (I b) (J b)) • G J := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_smul, hweights]

theorem LinkAtlas.exists_continuous_hmTangentFrameJet
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source)
    (j : ℕ) (a : Fin j → Fin 3) :
    ∃ F : hmSphere → Vec 3, Continuous F ∧
      ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
        F ((A.param i) p) = hmTangentFrameJet (A.param i) u j a p := by
  classical
  let chart (θ : hmSphere) : Fin A.count := (A.covers θ).choose
  have hchart (θ : hmSphere) : θ ∈ (A.param (chart θ)).target :=
    (A.covers θ).choose_spec
  let F (θ : hmSphere) : Vec 3 :=
    hmTangentFrameJet (A.param (chart θ)) u j a ((A.param (chart θ)).symm θ)
  have hF (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source) :
      F ((A.param i) p) = hmTangentFrameJet (A.param i) u j a p := by
    let θ := (A.param i) p
    exact A.hmTangentFrameJet_eq_on_overlap u htan hsmooth (chart θ) i
      ((A.param (chart θ)).map_target (hchart θ)) hp
      ((A.param (chart θ)).right_inv (hchart θ)) j a
  have hframe (i : Fin A.count) {p : Vec 2} (hp : p ∈ (A.param i).source) :
      ContinuousAt (fun q => hmTangentFrameJet (A.param i) u j a q) p := by
    let x := A.param i
    have hnear := x.open_source.mem_nhds hp
    let weight (I : Fin j → Fin 2) (q : Vec 2) : ℝ :=
      ∏ b : Fin j, projectedChartCoeff x q (I b) (a b)
    have hweight (I : Fin j → Fin 2) : ContinuousAt (weight I) p :=
      continuousAt_finset_prod_frameJet Finset.univ
        (fun b q => projectedChartCoeff x q (I b) (a b))
        (fun b _ => continuousAt_projectedChartCoeff A i hp (I b) (a b))
    let summand (I : Fin j → Fin 2) (q : Vec 2) : Vec 3 :=
      weight I q • hmChartJet x u j q I
    have hsummand (I : Fin j → Fin 2) : ContinuousAt (summand I) p := by
      have hjet : ContinuousAt (fun q => hmChartJet x u j q I) p :=
        ((A.contDiffOn_hmChartJet u hsmooth i j 0 I).continuousOn p hp).continuousAt hnear
      exact (hweight I).smul hjet
    change ContinuousAt (fun q => ∑ I : Fin j → Fin 2, summand I q) p
    exact continuousAt_finset_sum_frameJet Finset.univ summand (fun I _ => hsummand I)
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro θ
  let i := chart θ
  have hi : θ ∈ (A.param i).target := hchart θ
  have hp : (A.param i).symm θ ∈ (A.param i).source := (A.param i).map_target hi
  have hlocal : ContinuousAt (fun η : hmSphere =>
      hmTangentFrameJet (A.param i) u j a ((A.param i).symm η)) θ :=
    (hframe i hp).comp ((A.param i).continuousAt_symm hi)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(A.param i).open_target.mem_nhds hi] with η hη
  have he := hF i ((A.param i).symm η) ((A.param i).map_target hη)
  rw [(A.param i).right_inv hη] at he
  exact he

end

end Schauder
