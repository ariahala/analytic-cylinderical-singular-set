import Schauder.Geometry.Link.Jets.LinkSecondChartJetTransition
import Schauder.Geometry.Link.Charts.LinkChristoffelTransition
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem allJet_sum_empty {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 0 → α) → M) :
    (∑ J, f J) = f (fun b => Fin.elim0 b) := by
  classical
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) ?_
  intro J _ hJ
  exact (hJ (funext fun b => Fin.elim0 b)).elim

private theorem allJet_sum_succ {α M : Type*} [Fintype α] [AddCommMonoid M]
    {k : ℕ} (f : (Fin (k + 1) → α) → M) :
    (∑ I, f I) = ∑ r : α, ∑ J : Fin k → α, f (Fin.cons r J) := by
  classical
  let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
    { toFun := fun I => (I 0, fun b => I b.succ)
      invFun := fun x => Fin.cons x.1 x.2
      left_inv := by
        intro I
        funext b
        refine Fin.cases ?_ (fun c => ?_) b
        · simp only [Fin.cons_zero]
        · simp only [Fin.cons_succ]
      right_inv := by
        intro x
        apply Prod.ext
        · simp only [Fin.cons_zero]
        · funext b
          simp only [Fin.cons_succ] }
  calc
    (∑ I, f I) = ∑ x : α × (Fin k → α), f (Fin.cons x.1 x.2) :=
      Fintype.sum_equiv e _ _ fun I => congrArg f (e.left_inv I).symm
    _ = _ := Fintype.sum_prod_type _

private theorem allJet_prod_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (b : ι) :
    (∏ c, f c) = (∏ c ∈ Finset.univ.erase b, f c) * f b := by
  rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ b)]

private theorem allJet_reindex_update {k d : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (b : Fin k)
    (O : (Fin k → α) → ℝ)
    (hO : ∀ J s, O (Function.update J b s) = O J)
    (f : α → ℝ) (K : α → α → ℝ) (V : (Fin k → α) → Vec d) :
    (∑ J : Fin k → α, ∑ t : α,
      (O J * f (J b) * K (J b) t) • V (Function.update J b t)) =
      ∑ J : Fin k → α, (O J * (∑ s : α, f s * K s (J b))) • V J := by
  classical
  let swap (x : (Fin k → α) × α) : (Fin k → α) × α :=
    (Function.update x.1 b x.2, x.1 b)
  have hswap : Function.Involutive swap := by
    intro x
    apply Prod.ext
    · change Function.update (Function.update x.1 b x.2) b (x.1 b) = x.1
      funext c
      by_cases hc : c = b
      · subst c
        rw [Function.update_self]
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    · exact Function.update_self b x.2 x.1
  let e : ((Fin k → α) × α) ≃ ((Fin k → α) × α) :=
    ⟨swap, swap, hswap, hswap⟩
  calc
    _ = ∑ x : (Fin k → α) × α,
        (O x.1 * f (x.1 b) * K (x.1 b) x.2) • V (Function.update x.1 b x.2) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ x : (Fin k → α) × α,
        (O x.1 * f x.2 * K x.2 (x.1 b)) • V x.1 := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      change _ = (O (Function.update x.1 b x.2) * f (x.1 b) *
        K (x.1 b) (Function.update x.1 b x.2 b)) • V (Function.update x.1 b x.2)
      rw [hO, Function.update_self]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      simp only [mul_assoc]

private theorem allJet_fderiv_prod {ι : Type*} [DecidableEq ι] {n : ℕ}
    {p e : Vec n} (s : Finset ι) (f : ι → Vec n → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    DifferentiableAt ℝ (fun z => ∏ i ∈ s, f i z) p ∧
      fderiv ℝ (fun z => ∏ i ∈ s, f i z) p e =
        ∑ i ∈ s, (∏ j ∈ s.erase i, f j p) * fderiv ℝ (f i) p e := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hrest := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hd := (hf i (Finset.mem_insert_self i s)).hasFDerivAt.mul
      hrest.1.hasFDerivAt
    have hfun : (fun z => ∏ j ∈ insert i s, f j z) =
        fun z => f i z * (∏ j ∈ s, f j z) :=
      funext fun z => Finset.prod_insert hi
    refine ⟨hfun.symm ▸ hd.differentiableAt, ?_⟩
    have hderiv := hd.fderiv
    change fderiv ℝ (fun z => f i z * (∏ j ∈ s, f j z)) p = _ at hderiv
    rw [hfun, hderiv, Finset.sum_insert hi]
    have herase : (insert i s).erase i = s := by
      ext x
      by_cases hx : x = i
      · subst x
        simp [hi]
      · simp [hx]
    have htail : (∑ j ∈ s, (∏ x ∈ (insert i s).erase j, f x p) *
          fderiv ℝ (f j) p e) =
        f i p * (∑ j ∈ s, (∏ x ∈ s.erase j, f x p) * fderiv ℝ (f j) p e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hs : (insert i s).erase j = insert i (s.erase j) := by
        ext x
        by_cases hx : x = i
        · subst x
          simp [Ne.symm hji]
        · simp [hx]
      rw [hs, Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
      rw [mul_assoc]
    rw [herase, htail]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hrest.2]
    ring

private theorem allJet_hasFDerivAt_sum {ι : Type*} {n d : ℕ} {p : Vec n}
    (s : Finset ι) (f : ι → Vec n → Vec d) (D : ι → Vec n →L[ℝ] Vec d)
    (hD : ∀ i ∈ s, HasFDerivAt (f i) (D i) p) :
    HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, D i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (hasFDerivAt_const (x := p) (0 : Vec d))
  | @insert i s hi ih =>
    have hd := (hD i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))
    have hfun : (fun z => ∑ j ∈ insert i s, f j z) =
        fun z => f i z + ∑ j ∈ s, f j z :=
      funext fun z => Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    exact hd

private theorem allJet_map_coordinates {n d : ℕ}
    (D : Vec n →L[ℝ] Vec d) (v : Vec n) :
    D v = ∑ a : Fin n, v a • D (EuclideanSpace.single a 1) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hrepr (a : Fin n) : b.repr v a = v a := by
    first
    | rfl
    | simpa only [b] using EuclideanSpace.basisFun_repr v a
  have hv : (∑ a : Fin n, v a • EuclideanSpace.single a 1) = v := by
    simpa only [hrepr, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      using b.sum_repr v
  calc
    D v = D (∑ a : Fin n, v a • EuclideanSpace.single a 1) := congrArg D hv.symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem allJet_mem_normal {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (u : SmoothNormalSection A) (i : Fin A.count)
    (p : Vec l) (k : ℕ) (I : Fin k → Fin l) :
    linkChartJet (A.param i) u.val k p I ∈ sphericalNormalFiber Γ ((A.param i) p) := by
  induction k with
  | zero =>
    exact (u.val ((A.param i) p)).property
  | succ k ih =>
    let W := sphericalNormalFiber Γ ((A.param i) p)
    let J : Fin k → Fin l := fun b => I b.succ
    let F (K : Fin k → Fin l) (z : Vec l) := linkChartJet (A.param i) u.val k z K
    change W.starProjection (chartPartial (I 0) (F J) p) -
      (∑ b : Fin k, ∑ c : Fin l,
        linkChristoffel (A.param i) p (I 0) (J b) c • F (Function.update J b c) p) ∈ W
    apply W.sub_mem
    · rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      exact (W.orthogonalProjectionOnto _).property
    · apply W.sum_mem
      intro b _
      apply W.sum_mem
      intro c _
      exact W.smul_mem _ (ih (Function.update J b c))

private theorem allJet_projection_fix {d : ℕ}
    (W : Submodule ℝ (Vec d)) {v : Vec d} (hv : v ∈ W) :
    W.starProjection v = v := by
  have hp : W.starProjection v ∈ W := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    exact (W.orthogonalProjectionOnto v).property
  have ho : v - W.starProjection v ∈ Wᗮ := by
    first
    | exact W.sub_starProjection_mem_orthogonal v
    | simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
        W.sub_orthogonalProjectionOnto_mem_orthogonal v
  change ∀ w ∈ W, ⟪w, v - W.starProjection v⟫_ℝ = 0 at ho
  have hsq : ‖v - W.starProjection v‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using ho _ (W.sub_mem hv hp)
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq)))).symm

set_option maxHeartbeats 1200000 in
private theorem allJet_cons_recurrence {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (u : SmoothNormalSection A) (j : Fin A.count)
    (q : Vec l) (k : ℕ) (r : Fin l) (J : Fin k → Fin l) :
    linkChartJet (A.param j) u.val (k + 1) q (Fin.cons r J) =
      (sphericalNormalFiber Γ ((A.param j) q)).starProjection
        (chartPartial r (fun z => linkChartJet (A.param j) u.val k z J) q) -
      ∑ b : Fin k, ∑ t : Fin l, linkChristoffel (A.param j) q r (J b) t •
        linkChartJet (A.param j) u.val k q (Function.update J b t) := by
  let y := A.param j
  let G (L : Fin k → Fin l) (z : Vec l) := linkChartJet y u.val k z L
  let R (a : Fin l) (T : Fin k → Fin l) : Vec d :=
    (sphericalNormalFiber Γ (y q)).starProjection (chartPartial a (G T) q) -
      ∑ b : Fin k, ∑ t : Fin l,
        linkChristoffel y q a (T b) t • G (Function.update T b t) q
  let I : Fin (k + 1) → Fin l := Fin.cons r J
  have hhead : I 0 = r := by
    simp only [I, Fin.cons_zero]
  have htail : (fun b : Fin k => I b.succ) = J := by
    funext b
    simp only [I, Fin.cons_succ]
  change R (I 0) (fun b => I b.succ) = R r J
  exact congrArg₂ R hhead htail

private theorem allJet_cons_weight {α β : Type*} {k : ℕ}
    (f : α → β → ℝ) (I : Fin (k + 1) → α) (r : β) (J : Fin k → β) :
    (∏ b : Fin (k + 1), f (I b) ((Fin.cons r J : Fin (k + 1) → β) b)) =
      f (I 0) r * ∏ b : Fin k, f (I b.succ) (J b) := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

set_option maxHeartbeats 1200000 in
theorem LinkAtlas.linkChartJet_transition {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (k : ℕ) (I : Fin k → Fin l) :
    let τ : Vec l → Vec l := fun x => (A.param j).symm ((A.param i) x)
    linkChartJet (A.param i) u.val k p I =
      ∑ J : Fin k → Fin l, (∏ a : Fin k, (chartPartial (I a) τ p) (J a)) •
        linkChartJet (A.param j) u.val k q J := by
  classical
  induction k generalizing p q with
  | zero =>
    intro τ
    rw [allJet_sum_empty]
    change (u.val ((A.param i) p)).val =
      (∏ a : Fin 0, (chartPartial (I a) τ p) ((fun b => Fin.elim0 b) a)) •
        (u.val ((A.param j) q)).val
    simpa only [Fin.prod_univ_zero, one_smul] using
      congrArg (fun θ : Γ => (u.val θ).val) h
  | succ k ih =>
    intro τ
    by_cases hk : k = 1
    · subst k
      have hI : I = ![I 0, I 1] := by
        funext b
        fin_cases b <;> rfl
      calc
        _ = linkChartJet (A.param i) u.val 2 p ![I 0, I 1] :=
          congrArg (linkChartJet (A.param i) u.val 2 p) hI
        _ = ∑ r : Fin l, ∑ s : Fin l,
            ((chartPartial (I 0) τ p) r * (chartPartial (I 1) τ p) s) •
              linkChartJet (A.param j) u.val 2 q ![r, s] :=
          A.linkChartJet_two_transition hsphere u i j hp hq h (I 0) (I 1)
        _ = _ := by
          symm
          rw [allJet_sum_succ]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [allJet_sum_succ]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [allJet_sum_empty]
          have hJ : Fin.cons r (Fin.cons s (fun b : Fin 0 => Fin.elim0 b)) =
              (![r, s] : Fin 2 → Fin l) := by
            funext b
            fin_cases b <;> rfl
          rw [hJ]
          simp [Fin.prod_univ_succ]
    · let x := A.param i
      let y := A.param j
      let a := I 0
      let T : Fin k → Fin l := fun b => I b.succ
      let F (J : Fin k → Fin l) (z : Vec l) := linkChartJet x u.val k z J
      let G (J : Fin k → Fin l) (z : Vec l) := linkChartJet y u.val k z J
      let P := (sphericalNormalFiber Γ (x p)).starProjection
      let M (m : Fin l) (z : Vec l) (s : Fin l) := (chartPartial m τ z) s
      let X (m s : Fin l) := M m p s
      let W (L J : Fin k → Fin l) (z : Vec l) := ∏ b : Fin k, M (L b) z (J b)
      let O (b : Fin k) (J : Fin k → Fin l) :=
        ∏ c ∈ Finset.univ.erase b, X (T c) (J c)
      let D (b : Fin k) (s : Fin l) := (chartPartial a (chartPartial (T b) τ) p) s
      let C (b : Fin k) (m : Fin l) := linkChristoffel x p a (T b) m
      let K (r s t : Fin l) := linkChristoffel y q r s t
      have htgt : x p ∈ y.target := by
        rw [show x p = y q from h]
        exact y.map_source hq
      have hτ : τ p = q := by
        change y.symm (x p) = q
        rw [show x p = y q from h, y.left_inv hq]
      have hP : (sphericalNormalFiber Γ (y q)).starProjection = P :=
        congrArg (fun θ : Γ => (sphericalNormalFiber Γ θ).starProjection) h.symm
      have hgerm : F T =ᶠ[𝓝 p] fun z => ∑ J, W T J z • G J (τ z) := by
        have hxnear : ∀ᶠ z in 𝓝 p, z ∈ x.source := x.open_source.mem_nhds hp
        have hynear : ∀ᶠ z in 𝓝 p, x z ∈ y.target :=
          x.continuousAt hp (y.open_target.mem_nhds htgt)
        filter_upwards [hxnear, hynear] with z hz hy
        exact ih (p := z) (q := τ z) hz (y.map_target hy) (y.right_inv hy).symm T
      have hpoint (L : Fin k → Fin l) : F L p = ∑ J, W L J p • G J q :=
        ih (p := p) (q := q) hp hq h L

      -- Differentiate the induction equality on the overlap.
      let e : Vec l := EuclideanSpace.single a 1
      have ht : ContDiffAt ℝ 2 τ p := A.contDiffAt_transition hp htgt 2
      have ht' : DifferentiableAt ℝ τ p := ht.differentiableAt (by norm_num)
      have hDt : DifferentiableAt ℝ (fderiv ℝ τ) p :=
        (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hentry (m s : Fin l) : DifferentiableAt ℝ (fun z => M m z s) p ∧
          fderiv ℝ (fun z => M m z s) p e = (chartPartial a (chartPartial m τ) p) s := by
        have hm : DifferentiableAt ℝ (chartPartial m τ) p :=
          (hDt.hasFDerivAt.clm_apply
            (hasFDerivAt_const (x := p) (EuclideanSpace.single m 1 : Vec l))).differentiableAt
        let L : Vec l →ₗ[ℝ] ℝ :=
          { toFun := fun v => v s
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let Lc := L.toContinuousLinearMap
        have hd : HasFDerivAt (fun z => M m z s)
            (Lc.comp (fderiv ℝ (chartPartial m τ) p)) p :=
          Lc.hasFDerivAt.comp p hm.hasFDerivAt
        refine ⟨hd.differentiableAt, ?_⟩
        rw [hd.fderiv] <;> rfl
      have hweight (J : Fin k → Fin l) : DifferentiableAt ℝ (W T J) p ∧
          fderiv ℝ (W T J) p e = ∑ b, O b J * D b (J b) := by
        obtain ⟨hd, hd'⟩ := allJet_fderiv_prod (p := p) (e := e) Finset.univ
          (fun b z => M (T b) z (J b)) (fun b _ => (hentry (T b) (J b)).1)
        refine ⟨hd, hd'.trans ?_⟩
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [(hentry (T b) (J b)).2]
      have hcomp (J : Fin k → Fin l) :
          HasFDerivAt (fun z => G J (τ z))
            ((fderiv ℝ (G J) q).comp (fderiv ℝ τ p)) p := by
        have hg : DifferentiableAt ℝ (G J) q :=
          ((A.contDiffOn_linkChartJet hsphere u j k J 1).contDiffAt
            (y.open_source.mem_nhds hq)).differentiableAt (by norm_num)
        have hgτ : HasFDerivAt (G J) (fderiv ℝ (G J) q) (τ p) := by
          rw [hτ]
          exact hg.hasFDerivAt
        exact hgτ.comp p ht'.hasFDerivAt
      have hterm (J : Fin k → Fin l) := (hweight J).1.hasFDerivAt.smul (hcomp J)
      have hsum := allJet_hasFDerivAt_sum (p := p) Finset.univ
        (fun J z => W T J z • G J (τ z))
        (fun J => fderiv ℝ (fun z => W T J z • G J (τ z)) p)
        (fun J _ => (hterm J).differentiableAt.hasFDerivAt)
      have hraw : chartPartial a (F T) p =
          ∑ J, ((∑ b, O b J * D b (J b)) • G J q +
            W T J p • (∑ r : Fin l, X a r • chartPartial r (G J) q)) := by
        change fderiv ℝ (F T) p e = _
        rw [(hsum.congr_of_eventuallyEq hgerm).fderiv, ContinuousLinearMap.sum_apply]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hchain : fderiv ℝ (G J) q (fderiv ℝ τ p e) =
            ∑ r : Fin l, X a r • chartPartial r (G J) q :=
          allJet_map_coordinates (fderiv ℝ (G J) q) (chartPartial a τ p)
        have hd := (hterm J).fderiv
        change fderiv ℝ (fun z => W T J z • G J (τ z)) p = _ at hd
        rw [hd]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hτ,
          (hweight J).2, hchain] <;> first | rfl | exact add_comm _ _

      -- Collect all terms with a specified output slot.
      let slot (b : Fin k) (f : Fin l → ℝ) : Vec d :=
        ∑ J, (O b J * f (J b)) • G J q
      let H : Vec d := ∑ b, slot b (D b)
      let L : Vec d := ∑ b, slot b (fun t => ∑ m : Fin l, C b m * X m t)
      let R : Vec d := ∑ b, slot b
        (fun t => ∑ r : Fin l, ∑ s : Fin l, X a r * X (T b) s * K r s t)
      let E : Vec d := ∑ r : Fin l, ∑ J,
        (X a r * W T J p) • P (chartPartial r (G J) q)
      have hfix (J : Fin k → Fin l) : P (G J q) = G J q := by
        rw [← hP]
        exact allJet_projection_fix _ (allJet_mem_normal A u j q k J)
      have hproject : P (chartPartial a (F T) p) = H + E := by
        rw [hraw]
        have hmul (J : Fin k → Fin l) (r : Fin l) :
            W T J p * X a r = X a r * W T J p := mul_comm _ _
        simp only [map_sum, map_add, map_smul, hfix, Finset.sum_add_distrib,
          Finset.sum_smul, Finset.smul_sum, smul_smul, hmul, H, slot, E]
        congr 1 <;> exact Finset.sum_comm
      have hcoeff (b : Fin k) (t : Fin l) :
          D b t + (∑ r : Fin l, ∑ s : Fin l, X a r * X (T b) s * K r s t) =
            ∑ m : Fin l, C b m * X m t :=
        A.linkChristoffel_transition i j hp hq h a (T b) t
      have hLHR : L = H + R := by
        simp only [L, ← hcoeff, slot, mul_add, add_smul, Finset.sum_add_distrib, H, R]

      have hO (b : Fin k) (J : Fin k → Fin l) (s : Fin l) :
          O b (Function.update J b s) = O b J := by
        apply Finset.prod_congr rfl
        intro c hc
        rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
      have hfactor (b : Fin k) (J : Fin k → Fin l) :
          W T J p = O b J * X (T b) (J b) :=
        allJet_prod_factor (fun c => X (T c) (J c)) b
      have hupdate (b : Fin k) (m : Fin l) (J : Fin k → Fin l) :
          W (Function.update T b m) J p = O b J * X m (J b) := by
        change (∏ c : Fin k, X (Function.update T b m c) (J c)) = _
        rw [allJet_prod_factor _ b, Function.update_self]
        apply congrArg (· * X m (J b))
        apply Finset.prod_congr rfl
        intro c hc
        rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
      have hleft :
          (∑ b : Fin k, ∑ m : Fin l, C b m • F (Function.update T b m) p) = L := calc
        _ = ∑ b : Fin k, ∑ m : Fin l, ∑ J,
            (C b m * W (Function.update T b m) J p) • G J q := by
          simp only [hpoint, Finset.smul_sum, smul_smul]
        _ = ∑ b : Fin k, ∑ J, ∑ m : Fin l,
            (O b J * (C b m * X m (J b))) • G J q := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun m _ => ?_
          rw [hupdate]
          exact congrArg (fun t : ℝ => t • G J q) (mul_left_comm _ _ _)
        _ = L := by simp only [L, slot, Finset.mul_sum, Finset.sum_smul]

      have hrightCorrection :
          (∑ r : Fin l, ∑ J : Fin k → Fin l, ∑ b : Fin k, ∑ t : Fin l,
            ((X a r * W T J p) * K r (J b) t) • G (Function.update J b t) q) = R := calc
        _ = ∑ r : Fin l, ∑ b : Fin k, ∑ J : Fin k → Fin l, ∑ t : Fin l,
            (O b J * (X a r * X (T b) (J b)) * K r (J b) t) •
              G (Function.update J b t) q := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun J _ =>
            Finset.sum_congr rfl fun t _ => ?_
          rw [hfactor b J, mul_left_comm (X a r)]
        _ = ∑ r : Fin l, ∑ b : Fin k,
            slot b (fun t => ∑ s : Fin l, X a r * X (T b) s * K r s t) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ =>
            allJet_reindex_update b (O b) (hO b)
              (fun s => X a r * X (T b) s) (K r) (fun J => G J q)
        _ = ∑ b : Fin k, ∑ r : Fin l,
            slot b (fun t => ∑ s : Fin l, X a r * X (T b) s * K r s t) :=
          Finset.sum_comm
        _ = R := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [slot, Finset.mul_sum, Finset.sum_smul]
          exact Finset.sum_comm
      have hrecj (r : Fin l) (J : Fin k → Fin l) :
          linkChartJet y u.val (k + 1) q (Fin.cons r J) =
            P (chartPartial r (G J) q) -
              ∑ b : Fin k, ∑ t : Fin l, K r (J b) t • G (Function.update J b t) q := by
        rw [allJet_cons_recurrence A u j q k r J, hP]
      have hright :
          (∑ r : Fin l, ∑ J : Fin k → Fin l,
            (X a r * W T J p) • linkChartJet y u.val (k + 1) q (Fin.cons r J)) =
            E - R := by
        simp only [hrecj, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
        change E - _ = E - R
        rw [hrightCorrection]
      conv_rhs => rw [allJet_sum_succ]
      calc
        _ = P (chartPartial a (F T) p) -
            ∑ b : Fin k, ∑ m : Fin l, C b m • F (Function.update T b m) p := rfl
        _ = E - R := by
          rw [hproject, hleft, hLHR]
          abel
        _ = ∑ r : Fin l, ∑ J : Fin k → Fin l,
            (X a r * W T J p) • linkChartJet y u.val (k + 1) q (Fin.cons r J) :=
          hright.symm
        _ = _ := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun J _ => ?_
          exact congrArg
            (fun c : ℝ => c • linkChartJet y u.val (k + 1) q (Fin.cons r J))
            (allJet_cons_weight (fun m s => X m s) I r J).symm

end Schauder
