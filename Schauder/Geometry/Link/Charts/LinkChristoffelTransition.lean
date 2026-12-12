import Schauder.Geometry.Link.Jets.LinkFirstFrameJetOverlap
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem transition_sum_coordinates {n : ℕ} (v : Vec n) :
    (∑ a : Fin n, v a • EuclideanSpace.single a 1) = v := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hrepr (a : Fin n) : b.repr v a = v a := by
    first
    | rfl
    | simpa only [b] using EuclideanSpace.basisFun_repr v a
  simpa only [hrepr, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    using b.sum_repr v

private theorem transition_map_coordinates {n m : ℕ}
    (D : Vec n →L[ℝ] Vec m) (v : Vec n) :
    D v = ∑ a : Fin n, v a • D (EuclideanSpace.single a 1) := calc
  D v = D (∑ a : Fin n, v a • EuclideanSpace.single a 1) :=
    congrArg D (transition_sum_coordinates v).symm
  _ = _ := by simp only [map_sum, map_smul]

private theorem transition_coord_sum {n : ℕ} (g : Fin n → ℝ) (c : Fin n) :
    (∑ k : Fin n, g k • EuclideanSpace.single k 1 : Vec n) c = g c := by
  let L : Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun v => v c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL (v : Vec n) : L v = v c := rfl
  change L (∑ k : Fin n, g k • EuclideanSpace.single k 1) = g c
  rw [map_sum, Finset.sum_eq_single c]
  · rw [map_smul, hL, smul_eq_mul]
    change g c * (Pi.single c (1 : ℝ) : ∀ _ : Fin n, ℝ) c = g c
    rw [Pi.single_eq_same, mul_one]
  · intro k _ hk
    rw [map_smul, hL, smul_eq_mul]
    change g k * (Pi.single k (1 : ℝ) : ∀ _ : Fin n, ℝ) c = 0
    simp [Pi.single, hk, Ne.symm hk]
  · intro hc
    exact (hc (Finset.mem_univ c)).elim

private theorem transition_projection_residual {d : ℕ}
    (W : Submodule ℝ (Vec d)) (E : Vec d) :
    E - W.starProjection E ∈ Wᗮ := by
  first
  | exact W.sub_starProjection_mem_orthogonal E
  | simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
      W.sub_orthogonalProjectionOnto_mem_orthogonal E

private theorem transition_projection_unique {d : ℕ}
    (W : Submodule ℝ (Vec d)) (E z : Vec d)
    (hz : z ∈ W) (horth : E - z ∈ Wᗮ) :
    W.starProjection E = z := by
  have hp : W.starProjection E ∈ W := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    exact (W.orthogonalProjectionOnto E).property
  have hm : W.starProjection E - z ∈ W := W.sub_mem hp hz
  have ho : W.starProjection E - z ∈ Wᗮ := by
    rw [show W.starProjection E - z = (E - z) - (E - W.starProjection E) by abel]
    exact Wᗮ.sub_mem horth (transition_projection_residual W E)
  change ∀ w ∈ W, ⟪w, W.starProjection E - z⟫_ℝ = 0 at ho
  have hsq : ‖W.starProjection E - z‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using ho _ hm
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq)))

private theorem transition_project_vector {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (E : Vec d) :
    (linkTangentFiber Γ ((A.param i) p)).starProjection E =
      ∑ c : Fin l, (∑ t : Fin l, (linkChartMetric (A.param i) p)⁻¹ c t *
        ⟪linkChartVector (A.param i) t p, E⟫_ℝ) • linkChartVector (A.param i) c p := by
  classical
  let x := A.param i
  let D := fderiv ℝ (fun z : Vec l => (x z).val) p
  let X (b : Fin l) := linkChartVector x b p
  let g := linkChartMetric x p
  let B (b : Fin l) := ⟪X b, E⟫_ℝ
  let C (c : Fin l) := ∑ t : Fin l, g⁻¹ c t * B t
  let W := linkTangentFiber Γ (x p)
  let z : Vec d := ∑ c : Fin l, C c • X c
  have hW : W = D.toLinearMap.range := A.linkTangentFiber_eq_range_chartDerivative hp
  have hvec (b : Fin l) : D (EuclideanSpace.single b 1) = X b := rfl
  have hgram (b c : Fin l) : ⟪X b, X c⟫_ℝ = g b c := rfl
  have hz : z ∈ W := by
    rw [hW]
    refine ⟨∑ c : Fin l, C c • EuclideanSpace.single c 1, ?_⟩
    change D (∑ c : Fin l, C c • EuclideanSpace.single c 1) = z
    calc
      _ = ∑ c : Fin l, C c • D (EuclideanSpace.single c 1) := by
        simp only [map_sum, map_smul]
      _ = z := Finset.sum_congr rfl fun c _ =>
        congrArg (fun w : Vec d => C c • w) (hvec c)
  have hinv : g * g⁻¹ = 1 :=
    Matrix.mul_nonsing_inv g (ne_of_gt (A.posDef_chartMetric hp).det_pos).isUnit
  have hpair (b : Fin l) : ⟪X b, z⟫_ℝ = B b := calc
    _ = ∑ c : Fin l, g b c * (∑ t : Fin l, g⁻¹ c t * B t) := by
      simp only [z, inner_sum, real_inner_smul_right, hgram, C]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ t : Fin l, (g * g⁻¹) b t * B t := by
      change (∑ c : Fin l, g b c * (∑ t : Fin l, g⁻¹ c t * B t)) =
        ∑ t : Fin l, (∑ c : Fin l, g b c * g⁻¹ c t) * B t
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = B b := by
      rw [hinv]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
  have horth : E - z ∈ Wᗮ := by
    change ∀ w ∈ W, ⟪w, E - z⟫_ℝ = 0
    intro w hw
    rw [hW] at hw
    obtain ⟨v, rfl⟩ := hw
    change ⟪D v, E - z⟫_ℝ = 0
    rw [transition_map_coordinates D v, sum_inner]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hvec, real_inner_smul_left, inner_sub_right, hpair]
    change v c * (B c - B c) = 0
    rw [sub_self, mul_zero]
  exact transition_projection_unique W E z hz horth

private theorem transition_project_hessian {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b : Fin l) :
    (linkTangentFiber Γ ((A.param i) p)).starProjection
        (chartPartial a (linkChartVector (A.param i) b) p) =
      ∑ c : Fin l, linkChristoffel (A.param i) p a b c • linkChartVector (A.param i) c p := by
  rw [transition_project_vector A hp]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  unfold linkChristoffel
  apply Finset.sum_congr rfl
  intro t _
  first
  | rfl
  | rw [real_inner_comm (linkChartVector (A.param i) t p)
      (chartPartial a (linkChartVector (A.param i) b) p)]
  | ring_nf <;> rfl

private theorem transition_fderiv_partial {n m : ℕ} {f : Vec n → Vec m} {p : Vec n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) p) (b : Fin n) (v : Vec n) :
    fderiv ℝ (chartPartial b f) p v =
      (fderiv ℝ (fderiv ℝ f) p v) (EuclideanSpace.single b 1) := by
  let e : Vec n := EuclideanSpace.single b 1
  have hD := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (x := p) e)
  change fderiv ℝ (fun z => fderiv ℝ f z e) p v = _
  rw [hD.fderiv] <;>
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] <;> rfl

private theorem transition_second_chain {n m : ℕ}
    {f g : Vec n → Vec m} {τ : Vec n → Vec n} {p : Vec n}
    (ht : ContDiffAt ℝ 2 τ p) (hg : ContDiffAt ℝ 2 g (τ p)) (a b : Fin n)
    (hfirst : chartPartial b f =ᶠ[𝓝 p]
      fun z => fderiv ℝ g (τ z) (chartPartial b τ z)) :
    chartPartial a (chartPartial b f) p =
      fderiv ℝ g (τ p) (chartPartial a (chartPartial b τ) p) +
        ∑ r : Fin n, ∑ s : Fin n, ((chartPartial a τ p) r * (chartPartial b τ p) s) •
          chartPartial r (chartPartial s g) (τ p) := by
  have ht' : DifferentiableAt ℝ τ p := ht.differentiableAt (by norm_num)
  have hDt : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (τ p) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ (chartPartial b τ) p :=
    (hDt.hasFDerivAt.clm_apply
      (hasFDerivAt_const (x := p) (EuclideanSpace.single b 1 : Vec n))).differentiableAt
  have hcomp : HasFDerivAt (fun z => fderiv ℝ g (τ z))
      ((fderiv ℝ (fderiv ℝ g) (τ p)).comp (fderiv ℝ τ p)) p :=
    hDg.hasFDerivAt.comp p ht'.hasFDerivAt
  have hD := (hcomp.clm_apply hb.hasFDerivAt).congr_of_eventuallyEq hfirst
  let J := fderiv ℝ (fderiv ℝ g) (τ p)
  let u := chartPartial a τ p
  let v := chartPartial b τ p
  have hpartial :
      chartPartial a (chartPartial b f) p =
        fderiv ℝ g (τ p) (chartPartial a (chartPartial b τ) p) + J u v := by
    change fderiv ℝ (chartPartial b f) p (EuclideanSpace.single a 1) = _
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] <;>
      first | rfl | exact add_comm _ _
  have hexpand : J u v =
      ∑ r : Fin n, ∑ s : Fin n, (u r * v s) • chartPartial r (chartPartial s g) (τ p) := calc
    J u v = ∑ r : Fin n, u r • J (EuclideanSpace.single r 1) v :=
      transition_map_coordinates (J.flip v) u
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [transition_map_coordinates (J (EuclideanSpace.single r 1)) v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : chartPartial r (chartPartial s g) (τ p) =
          J (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) :=
        transition_fderiv_partial hDg s (EuclideanSpace.single r 1)
      rw [hs, mul_smul]
  rw [hpartial, hexpand]

theorem LinkAtlas.linkChristoffel_transition {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (a b c : Fin l) :
    let τ : Vec l → Vec l := fun x => (A.param j).symm ((A.param i) x)
    (chartPartial a (chartPartial b τ) p) c +
        (∑ r : Fin l, ∑ s : Fin l, (chartPartial a τ p) r *
          (chartPartial b τ p) s * linkChristoffel (A.param j) q r s c) =
      ∑ m : Fin l, linkChristoffel (A.param i) p a b m * (chartPartial m τ p) c := by
  classical
  intro τ
  let x := A.param i
  let y := A.param j
  let f (z : Vec l) := (x z).val
  let g (z : Vec l) := (y z).val
  have htgt : x p ∈ y.target := by
    change (A.param i) p ∈ (A.param j).target
    rw [h]
    exact y.map_source hq
  have hτ : τ p = q := by
    change y.symm (x p) = q
    rw [show x p = y q from h, y.left_inv hq]
  have ht : ContDiffAt ℝ 2 τ p := A.contDiffAt_transition hp htgt 2
  have hg : ContDiffAt ℝ 2 g (τ p) := by
    rw [hτ]
    exact (A.smooth_param j 2).contDiffAt (y.open_source.mem_nhds hq)
  have hfirst (m : Fin l) {z : Vec l} (hz : z ∈ x.source) (hy : x z ∈ y.target) :
      chartPartial m f z = fderiv ℝ g (τ z) (chartPartial m τ z) := by
    have hnear : ∀ᶠ w in 𝓝 z, x w ∈ y.target :=
      x.continuousAt hz (y.open_target.mem_nhds hy)
    have hover : f =ᶠ[𝓝 z] g ∘ τ :=
      hnear.mono fun w hw => (congrArg Subtype.val (y.right_inv hw)).symm
    have htz : DifferentiableAt ℝ τ z :=
      (A.contDiffAt_transition hz hy 1).differentiableAt (by norm_num)
    have hgz : DifferentiableAt ℝ g (τ z) :=
      ((A.smooth_param j 1).contDiffAt
        (y.open_source.mem_nhds (y.map_target hy))).differentiableAt (by norm_num)
    have hD := ((hgz.hasFDerivAt.comp z htz.hasFDerivAt).congr_of_eventuallyEq hover).fderiv
    exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single m 1)) hD
  have hfirst_germ : chartPartial b f =ᶠ[𝓝 p]
      fun z => fderiv ℝ g (τ z) (chartPartial b τ z) := by
    have hxnear : ∀ᶠ z in 𝓝 p, z ∈ x.source := x.open_source.mem_nhds hp
    have hynear : ∀ᶠ z in 𝓝 p, x z ∈ y.target :=
      x.continuousAt hp (y.open_target.mem_nhds htgt)
    filter_upwards [hxnear, hynear] with z hz hy
    exact hfirst b hz hy

  let D := fderiv ℝ g q
  let W := linkTangentFiber Γ (y q)
  let H := chartPartial a (chartPartial b τ) p
  let U := chartPartial a τ p
  let V := chartPartial b τ p
  let B (r s : Fin l) : Vec l :=
    ∑ k : Fin l, linkChristoffel y q r s k • EuclideanSpace.single k 1
  let S : Vec l := H + ∑ r : Fin l, ∑ s : Fin l, (U r * V s) • B r s
  let T : Vec l := ∑ m : Fin l, linkChristoffel x p a b m • chartPartial m τ p
  have hfirst_p (m : Fin l) : linkChartVector x m p = D (chartPartial m τ p) := by
    change chartPartial m f p = fderiv ℝ g q (chartPartial m τ p)
    simpa only [hτ] using hfirst m hp htgt
  have hhess : chartPartial a (linkChartVector x b) p =
      D H + ∑ r : Fin l, ∑ s : Fin l, (U r * V s) • chartPartial r (linkChartVector y s) q := by
    change chartPartial a (chartPartial b f) p =
      fderiv ℝ g q (chartPartial a (chartPartial b τ) p) +
        ∑ r : Fin l, ∑ s : Fin l, ((chartPartial a τ p) r * (chartPartial b τ p) s) •
          chartPartial r (chartPartial s g) q
    simpa only [hτ] using transition_second_chain ht hg a b hfirst_germ
  have hW : W = D.toLinearMap.range := A.linkTangentFiber_eq_range_chartDerivative hq
  have hproj_D (v : Vec l) : W.starProjection (D v) = D v := by
    apply transition_projection_unique W (D v) (D v)
    · rw [hW]
      exact ⟨v, rfl⟩
    · rw [sub_self]
      exact Wᗮ.zero_mem
  have hproj_j (r s : Fin l) :
      W.starProjection (chartPartial r (linkChartVector y s) q) = D (B r s) := by
    change (linkTangentFiber Γ ((A.param j) q)).starProjection
      (chartPartial r (linkChartVector (A.param j) s) q) = _
    rw [transition_project_hessian A hq r s]
    simp only [B, map_sum, map_smul] <;> rfl
  have hproj_i : W.starProjection (chartPartial a (linkChartVector x b) p) = D T := by
    have hWi : linkTangentFiber Γ (x p) = W :=
      congrArg (linkTangentFiber Γ) h
    calc
      _ = ∑ m : Fin l, linkChristoffel x p a b m • linkChartVector x m p := by
        rw [← hWi]
        exact transition_project_hessian A hp a b
      _ = D T := by
        change _ = D (∑ m : Fin l, linkChristoffel x p a b m • chartPartial m τ p)
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, hfirst_p m]
  have hproj_hess : W.starProjection (chartPartial a (linkChartVector x b) p) = D S := by
    rw [hhess]
    simp only [S, map_add, map_sum, map_smul, hproj_D, hproj_j]
  have hST : S = T :=
    (A.regular_param j q hq) (hproj_hess.symm.trans hproj_i)

  let L : Vec l →ₗ[ℝ] ℝ :=
    { toFun := fun v => v c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL (v : Vec l) : L v = v c := rfl
  have hB (r s : Fin l) : L (B r s) = linkChristoffel y q r s c :=
    transition_coord_sum (fun k => linkChristoffel y q r s k) c
  have hc := congrArg L hST
  simp only [S, T, map_add, map_sum, map_smul, smul_eq_mul] at hc
  simp only [hB, hL] at hc
  exact hc

end Schauder
