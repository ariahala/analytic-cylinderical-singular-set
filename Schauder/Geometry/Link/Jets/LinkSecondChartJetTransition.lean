import Schauder.Geometry.Link.Charts.LinkChristoffelTransition
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem secondJet_map_coordinates {n m : ℕ}
    (D : Vec n →L[ℝ] Vec m) (v : Vec n) :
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

private theorem secondJet_hasFDerivAt_sum {ι : Type*} {n m : ℕ} {p : Vec n}
    (s : Finset ι) (f : ι → Vec n → Vec m) (D : ι → Vec n →L[ℝ] Vec m)
    (hD : ∀ i ∈ s, HasFDerivAt (f i) (D i) p) :
    HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, D i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (hasFDerivAt_const (x := p) (0 : Vec m))
  | @insert i s hi ih =>
    have hd : HasFDerivAt (fun z => f i z + ∑ j ∈ s, f j z)
        (D i + ∑ j ∈ s, D j) p :=
      (hD i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hD j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hd

private theorem secondJet_projection_idempotent {d : ℕ}
    (W : Submodule ℝ (Vec d)) (v : Vec d) :
    W.starProjection (W.starProjection v) = W.starProjection v := by
  have hmem (z : Vec d) : W.starProjection z ∈ W := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    exact (W.orthogonalProjectionOnto z).property
  let z := W.starProjection v
  have hz : z - W.starProjection z ∈ W := W.sub_mem (hmem v) (hmem z)
  have horth : z - W.starProjection z ∈ Wᗮ := by
    first
    | exact W.sub_starProjection_mem_orthogonal z
    | simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
        W.sub_orthogonalProjectionOnto_mem_orthogonal z
  change ∀ w ∈ W, ⟪w, z - W.starProjection z⟫_ℝ = 0 at horth
  have hsq : ‖z - W.starProjection z‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using horth _ hz
  exact (sub_eq_zero.mp (norm_eq_zero.mp
    (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq)))).symm

theorem LinkAtlas.linkChartJet_two_transition {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (a b : Fin l) :
    let τ : Vec l → Vec l := fun x => (A.param j).symm ((A.param i) x)
    linkChartJet (A.param i) u.val 2 p ![a, b] =
      ∑ r : Fin l, ∑ s : Fin l,
        ((chartPartial a τ p) r * (chartPartial b τ p) s) •
          linkChartJet (A.param j) u.val 2 q ![r, s] := by
  classical
  intro τ
  let x := A.param i
  let y := A.param j
  let f (z : Vec l) := (u.val (x z)).val
  let g (z : Vec l) := (u.val (y z)).val
  let P (z : Vec l) := (sphericalNormalFiber Γ (x z)).starProjection
  let F (m : Fin l) (z : Vec l) := linkChartJet x u.val 1 z ![m]
  let G (s : Fin l) (z : Vec l) := linkChartJet y u.val 1 z ![s]
  have htgt : x p ∈ y.target := by
    rw [show x p = y q from h]
    exact y.map_source hq
  have hτ : τ p = q := by
    change y.symm (x p) = q
    rw [show x p = y q from h, y.left_inv hq]
  have hP : (sphericalNormalFiber Γ (y q)).starProjection = P p :=
    congrArg (fun θ : Γ => (sphericalNormalFiber Γ θ).starProjection) h.symm

  -- First jets transform on the open overlap, not just at the base point.
  have hfirst (m : Fin l) {z : Vec l} (hz : z ∈ x.source) (hy : x z ∈ y.target) :
      F m z = ∑ s : Fin l, (chartPartial m τ z) s • G s (τ z) := by
    have hnear : ∀ᶠ w in 𝓝 z, x w ∈ y.target :=
      x.continuousAt hz (y.open_target.mem_nhds hy)
    have hover : f =ᶠ[𝓝 z] g ∘ τ :=
      hnear.mono fun w hw =>
        (congrArg (fun θ : Γ => (u.val θ).val) (y.right_inv hw)).symm
    have htz : DifferentiableAt ℝ τ z :=
      (A.contDiffAt_transition hz hy 1).differentiableAt (by norm_num)
    have hgz : DifferentiableAt ℝ g (τ z) :=
      ((u.property j 1).contDiffAt
        (y.open_source.mem_nhds (y.map_target hy))).differentiableAt (by norm_num)
    have hD := ((hgz.hasFDerivAt.comp z htz.hasFDerivAt).congr_of_eventuallyEq hover).fderiv
    have hpartial : chartPartial m f z =
        fderiv ℝ g (τ z) (chartPartial m τ z) :=
      congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single m 1)) hD
    have hF : F m z = P z (chartPartial m f z) :=
      linkChartJet_one_eq x u.val z ![m]
    have hG (s : Fin l) : G s (τ z) = P z (chartPartial s g (τ z)) := by
      have hyz : y (τ z) = x z := y.right_inv hy
      change G s (τ z) = (sphericalNormalFiber Γ (x z)).starProjection
        (chartPartial s g (τ z))
      rw [← hyz]
      exact linkChartJet_one_eq y u.val (τ z) ![s]
    rw [hF, hpartial, secondJet_map_coordinates (fderiv ℝ g (τ z))
      (chartPartial m τ z), map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, hG] <;> rfl
  let B (s : Fin l) (z : Vec l) := (chartPartial b τ z) s
  have hfirst_germ : F b =ᶠ[𝓝 p] fun z => ∑ s : Fin l, B s z • G s (τ z) := by
    have hxnear : ∀ᶠ z in 𝓝 p, z ∈ x.source := x.open_source.mem_nhds hp
    have hynear : ∀ᶠ z in 𝓝 p, x z ∈ y.target :=
      x.continuousAt hp (y.open_target.mem_nhds htgt)
    filter_upwards [hxnear, hynear] with z hz hy
    exact hfirst b hz hy
  have hfirst_p (m : Fin l) :
      F m p = ∑ s : Fin l, (chartPartial m τ p) s • G s q := by
    simpa only [hτ] using hfirst m hp htgt

  -- Differentiate the germ in direction a, including the varying coefficients.
  let e : Vec l := EuclideanSpace.single a 1
  let U : Vec l := chartPartial a τ p
  let H (s : Fin l) := (chartPartial a (chartPartial b τ) p) s
  let w (r s : Fin l) := U r * B s p
  have ht : ContDiffAt ℝ 2 τ p := A.contDiffAt_transition hp htgt 2
  have ht' : DifferentiableAt ℝ τ p := ht.differentiableAt (by norm_num)
  have hDt : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpart : DifferentiableAt ℝ (chartPartial b τ) p :=
    (hDt.hasFDerivAt.clm_apply
      (hasFDerivAt_const (x := p) (EuclideanSpace.single b 1 : Vec l))).differentiableAt
  have hB (s : Fin l) : DifferentiableAt ℝ (B s) p ∧ fderiv ℝ (B s) p e = H s := by
    let L : Vec l →ₗ[ℝ] ℝ :=
      { toFun := fun v => v s
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Lc := L.toContinuousLinearMap
    have hd : HasFDerivAt (B s) (Lc.comp (fderiv ℝ (chartPartial b τ) p)) p :=
      Lc.hasFDerivAt.comp p hpart.hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv] <;> rfl
  have hcomp (s : Fin l) :
      HasFDerivAt (fun z => G s (τ z))
        ((fderiv ℝ (G s) q).comp (fderiv ℝ τ p)) p := by
    have hg : DifferentiableAt ℝ (G s) q :=
      ((A.contDiffOn_linkChartJet hsphere u j 1 ![s] 1).contDiffAt
        (y.open_source.mem_nhds hq)).differentiableAt (by norm_num)
    have hGq : HasFDerivAt (G s) (fderiv ℝ (G s) q) (τ p) := by
      rw [hτ]
      exact hg.hasFDerivAt
    change HasFDerivAt (G s ∘ τ) ((fderiv ℝ (G s) q).comp (fderiv ℝ τ p)) p
    exact hGq.comp p ht'.hasFDerivAt
  have hterm (s : Fin l) := (hB s).1.hasFDerivAt.smul (hcomp s)
  have hsum := secondJet_hasFDerivAt_sum (p := p) Finset.univ
    (fun (s : Fin l) z => B s z • G s (τ z))
    (fun s => fderiv ℝ (fun z => B s z • G s (τ z)) p)
    (fun s _ => (hterm s).differentiableAt.hasFDerivAt)
  have hraw : chartPartial a (F b) p =
      ∑ s : Fin l, (H s • G s q +
        B s p • (∑ r : Fin l, U r • chartPartial r (G s) q)) := by
    change fderiv ℝ (F b) p e = _
    rw [(hsum.congr_of_eventuallyEq hfirst_germ).fderiv, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hchain : fderiv ℝ (G s) q (fderiv ℝ τ p e) =
        ∑ r : Fin l, U r • chartPartial r (G s) q :=
      secondJet_map_coordinates (fderiv ℝ (G s) q) U
    have hproduct := (hterm s).fderiv
    change fderiv ℝ (fun z => B s z • G s (τ z)) p = _ at hproduct
    rw [hproduct]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hτ,
      (hB s).2, hchain] <;> first | rfl | exact add_comm _ _
  have hpartial : chartPartial a (F b) p =
      (∑ s : Fin l, H s • G s q) +
        ∑ r : Fin l, ∑ s : Fin l, w r s • chartPartial r (G s) q := calc
    _ = (∑ s : Fin l, H s • G s q) +
        ∑ s : Fin l, ∑ r : Fin l, w r s • chartPartial r (G s) q := by
      rw [hraw, Finset.sum_add_distrib]
      apply congrArg ((∑ s : Fin l, H s • G s q) + ·)
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, mul_comm (B s p) (U r)] <;> rfl
    _ = _ := congrArg ((∑ s : Fin l, H s • G s q) + ·) Finset.sum_comm

  -- The projection fixes the first jets; the Christoffel law handles their coefficients.
  have hfix (s : Fin l) : P p (G s q) = G s q := by
    rw [← hP]
    simp only [G, linkChartJet_one_eq]
    exact secondJet_projection_idempotent _ _
  let C (m : Fin l) := linkChristoffel x p a b m
  let K (r s t : Fin l) := linkChristoffel y q r s t
  have hsingle (m : Fin l) : (![m] : Fin 1 → Fin l) 0 = m := rfl
  have hpair_zero (r s : Fin l) : (![r, s] : Fin 2 → Fin l) 0 = r := rfl
  have hpair_one (r s : Fin l) : (![r, s] : Fin 2 → Fin l) 1 = s := rfl
  have hsecond_i : linkChartJet x u.val 2 p ![a, b] =
      P p (chartPartial a (F b) p) - ∑ m : Fin l, C m • F m p := by
    simpa only [P, F, C, linkChartJet_one_eq, hsingle, hpair_zero, hpair_one] using
      (linkChartJet_two_eq x u.val p ![a, b])
  have hsecond_j (r s : Fin l) : linkChartJet y u.val 2 q ![r, s] =
      P p (chartPartial r (G s) q) - ∑ t : Fin l, K r s t • G t q := by
    simpa only [G, K, linkChartJet_one_eq, hP, hsingle, hpair_zero, hpair_one] using
      (linkChartJet_two_eq y u.val q ![r, s])
  have hcoeff (t : Fin l) :
      H t + (∑ r : Fin l, ∑ s : Fin l, w r s * K r s t) =
        ∑ m : Fin l, C m * (chartPartial m τ p) t :=
    A.linkChristoffel_transition i j hp hq h a b t
  let L : Vec d := ∑ t : Fin l, H t • G t q
  let E : Vec d := ∑ r : Fin l, ∑ s : Fin l, w r s • P p (chartPartial r (G s) q)
  let R : Vec d := ∑ t : Fin l, (∑ r : Fin l, ∑ s : Fin l, w r s * K r s t) • G t q
  have hproject : P p (chartPartial a (F b) p) = L + E := by
    rw [hpartial]
    simp only [L, E, map_add, map_sum, map_smul, hfix]
  have hleft : (∑ m : Fin l, C m • F m p) = L + R := calc
    _ = ∑ m : Fin l, ∑ t : Fin l, (C m * (chartPartial m τ p) t) • G t q := by
      simp only [hfirst_p, Finset.smul_sum, smul_smul]
    _ = ∑ t : Fin l, (∑ m : Fin l, C m * (chartPartial m τ p) t) • G t q := by
      simp only [Finset.sum_smul]
      exact Finset.sum_comm
    _ = L + R := by
      simp only [← hcoeff, add_smul, Finset.sum_add_distrib, L, R]
  have hcorrection :
      (∑ r : Fin l, ∑ s : Fin l, w r s • (∑ t : Fin l, K r s t • G t q)) = R := calc
    _ = ∑ r : Fin l, ∑ s : Fin l, ∑ t : Fin l, (w r s * K r s t) • G t q := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ r : Fin l, ∑ t : Fin l, ∑ s : Fin l, (w r s * K r s t) • G t q :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t : Fin l, ∑ r : Fin l, ∑ s : Fin l, (w r s * K r s t) • G t q :=
      Finset.sum_comm
    _ = R := by simp only [R, Finset.sum_smul]
  have hright : (∑ r : Fin l, ∑ s : Fin l, w r s • linkChartJet y u.val 2 q ![r, s]) =
      E - R := by
    simp only [hsecond_j, smul_sub, Finset.sum_sub_distrib]
    change E - _ = E - R
    rw [hcorrection]
  change linkChartJet x u.val 2 p ![a, b] =
    ∑ r : Fin l, ∑ s : Fin l, w r s • linkChartJet y u.val 2 q ![r, s]
  rw [hsecond_i, hproject, hleft, hright]
  abel

end Schauder
