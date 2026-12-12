import Schauder.Geometry.Sphere.Spectral.HmProjectedPolynomialValueJetDensity
import Schauder.Geometry.Sphere.Polynomials.HmHomogeneousPolynomialHarmonicExpansion
import Schauder.Geometry.Sphere.Sobolev.HmSmoothTangentValueJetRealization

open private MvPolynomial.laplacian from Schauder.Geometry.Sphere.Polynomials.HmHarmonicRadialPowerLaplacian

namespace Schauder

open MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

private theorem hm_cp_contDiffOn_eval (k : ℕ) (s : Set (Vec 3))
    (q : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ k (fun x : Vec 3 => MvPolynomial.eval (fun b => x b) q) s := by
  induction q using MvPolynomial.induction_on
  · rename_i r
    simpa only [MvPolynomial.eval_C] using
      (contDiffOn_const : ContDiffOn ℝ k (fun _ : Vec 3 => r) s)
  · rename_i p q hp hq
    simpa only [MvPolynomial.eval_add] using hp.add hq
  · rename_i p b hp
    let L : Vec 3 →ₗ[ℝ] ℝ :=
      { toFun := fun x => x b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hb : ContDiffOn ℝ k (fun x : Vec 3 => x b) s :=
      L.toContinuousLinearMap.contDiff.contDiffOn
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hb

private theorem hm_cp_single_coord (a b : Fin 3) :
    (EuclideanSpace.single a (1 : ℝ) : Vec 3) b = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst b
    simp [EuclideanSpace.single, Pi.single_apply]
  · simp [EuclideanSpace.single, Pi.single_apply, h, Ne.symm h]

private def hm_cp_field (a : Fin 3) (q : MvPolynomial (Fin 3) ℝ)
    (θ : hmSphere) : Vec 3 :=
  MvPolynomial.eval (fun b => θ.val b) q •
    hmTangentProjection θ (EuclideanSpace.single a 1)

private def hm_cp_projection (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun := hmTangentProjection θ
  map_add' x y := by
    simp only [hmTangentProjection, inner_add_left, add_smul]
    abel
  map_smul' c x := by
    simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul,
      RingHom.id_apply]

private theorem hm_cp_radial_eval (θ : hmSphere) :
    MvPolynomial.eval (fun b => θ.val b)
      (∑ b : Fin 3, (MvPolynomial.X b : MvPolynomial (Fin 3) ℝ) ^ 2) = 1 := by
  have hunit : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  rw [map_sum]
  simp only [map_pow, MvPolynomial.eval_X]
  calc
    (∑ b : Fin 3, θ.val b ^ 2) = ‖θ.val‖ ^ 2 := by
      first
      | simpa only [Real.norm_eq_abs, sq_abs] using
          (PiLp.norm_sq_eq_of_L2 θ.val).symm
      | rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [pow_two]
    _ = 1 := by rw [hunit, one_pow]

private theorem hm_cp_realize (P : LinkAtlas 2 hmSphere)
    (a : Fin 3) (q : MvPolynomial (Fin 3) ℝ) :
    ∃ v : LinkJetL2 P 0, ∀ t : LinkJetIndex P 0,
      ∀ᵐ p ∂(volume : Measure (Vec 2)), (v t) p = hmWeightedJet P (hm_cp_field a q) t p := by
  let f (x : Vec 3) : Vec 3 :=
    MvPolynomial.eval (fun b => x b) q • EuclideanSpace.single a 1
  let g (x : Vec 3) : Vec 3 := f x - ⟪f x, x⟫_ℝ • x
  have hg (k : ℕ) : ContDiff ℝ k g := by
    have hf : ContDiffOn ℝ k f Set.univ :=
      (hm_cp_contDiffOn_eval k Set.univ q).smul contDiffOn_const
    have hid : ContDiffOn ℝ k (fun x : Vec 3 => x) Set.univ := contDiffOn_id
    exact contDiffOn_univ.mp (hf.sub ((hf.inner ℝ hid).smul hid))
  have hfield (θ : hmSphere) : hm_cp_field a q θ = g θ.val := by
    change _ = hm_cp_projection θ (f θ.val)
    exact ((hm_cp_projection θ).map_smul _ _).symm
  have hcont : Continuous (hm_cp_field a q) := by
    have heq : hm_cp_field a q = fun θ => g θ.val := funext hfield
    rw [heq]
    exact (hg 0).continuous.comp continuous_subtype_val
  have htan (θ : hmSphere) : ⟪hm_cp_field a q θ, θ.val⟫_ℝ = 0 := by
    have hunit : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
    have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hunit, one_pow]
    rw [hfield]
    change ⟪f θ.val - ⟪f θ.val, θ.val⟫_ℝ • θ.val, θ.val⟫_ℝ = 0
    simp only [inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
  have hsmooth (i : Fin P.count) (k : ℕ) :
      ContDiffOn ℝ k (fun p => hm_cp_field a q ((P.param i) p)) (P.param i).source := by
    let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
    have hx : ContDiffOn ℝ k x (P.param i).source := by
      letI := P.chartedSpace
      intro p hp
      have hm : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ x p :=
        (P.contMDiff_subtype_val ((P.param i) p)).comp p (P.contMDiffAt_param hp)
      exact (contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hm) k).contDiffWithinAt
    simp_rw [hfield]
    exact (hg k).comp_contDiffOn hx
  obtain ⟨v, _, hv⟩ := P.exists_hmTangentSobolev_valueJet _ hcont htan hsmooth
  exact ⟨v, hv⟩

private theorem hm_cp_weighted_add (P : LinkAtlas 2 hmSphere)
    (u v : hmSphere → Vec 3) (t : LinkJetIndex P 0) (p : Vec 2) :
    hmWeightedJet P (u + v) t p = hmWeightedJet P u t p + hmWeightedJet P v t p := by
  rcases t with ⟨j, i⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  by_cases hp : p ∈ P.integrationCell i.1
  · simp [hmWeightedJet, hmChartJet, Set.indicator_of_mem hp, Function.comp_def,
      Pi.add_apply, Finset.sum_add_distrib, smul_add]
  · simp [hmWeightedJet, Set.indicator_of_notMem hp]

private theorem hm_cp_weighted_zero (P : LinkAtlas 2 hmSphere)
    (t : LinkJetIndex P 0) (p : Vec 2) :
    hmWeightedJet P (0 : hmSphere → Vec 3) t p = 0 := by
  rcases t with ⟨j, i⟩
  have hj : j = (0 : Fin 1) := Fin.eq_zero j
  subst j
  by_cases hp : p ∈ P.integrationCell i.1
  · simp [hmWeightedJet, hmChartJet, Set.indicator_of_mem hp, Function.comp_def,
      Pi.zero_apply]
  · simp [hmWeightedJet, Set.indicator_of_notMem hp]

theorem LinkAtlas.closedSpan_hmHarmonicCoordinateProduct_valueJets
    (P : LinkAtlas 2 hmSphere) :
    (Submodule.span ℝ {v : LinkJetL2 P 0 | ∃ (d : ℕ)
      (H : MvPolynomial (Fin 3) ℝ) (a : Fin 3),
      H.IsHomogeneous d ∧ MvPolynomial.laplacian H = 0 ∧
        ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (v t) p = hmWeightedJet P (fun θ : hmSphere =>
            MvPolynomial.eval (fun i : Fin 3 => θ.val i) H •
              hmTangentProjection θ (EuclideanSpace.single a 1)) t p}).topologicalClosure =
      hmTangentSobolevSubspace P 0 := by
  classical
  let A : Set (LinkJetL2 P 0) :=
    {v | ∃ (d : ℕ) (H : MvPolynomial (Fin 3) ℝ) (a : Fin 3),
      H.IsHomogeneous d ∧ MvPolynomial.laplacian H = 0 ∧
      ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P (hm_cp_field a H) t p}
  let B : Set (LinkJetL2 P 0) :=
    {v | ∃ F : Fin 3 → MvPolynomial (Fin 3) ℝ,
      ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P
          (fun θ => hmTangentProjection θ
            (WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval (fun b => θ.val b) (F a))))
          t p}
  have hB : (Submodule.span ℝ B).topologicalClosure = hmTangentSobolevSubspace P 0 :=
    P.closedSpan_hmProjectedPolynomial_valueJets
  change (Submodule.span ℝ A).topologicalClosure = hmTangentSobolevSubspace P 0
  rw [← hB]
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro v ⟨d, H, a, _, _, hv⟩
    let F (b : Fin 3) : MvPolynomial (Fin 3) ℝ := if b = a then H else 0
    refine ⟨F, ?_⟩
    have heq : (fun θ : hmSphere => hmTangentProjection θ
        (WithLp.toLp 2 (fun b : Fin 3 => MvPolynomial.eval (fun j => θ.val j) (F b)))) =
        hm_cp_field a H := by
      funext θ
      have hx : WithLp.toLp 2
          (fun b : Fin 3 => MvPolynomial.eval (fun j => θ.val j) (F b)) =
          MvPolynomial.eval (fun j => θ.val j) H • EuclideanSpace.single a 1 := by
        ext b
        change MvPolynomial.eval (fun j => θ.val j) (F b) =
          MvPolynomial.eval (fun j => θ.val j) H * (EuclideanSpace.single a 1 : Vec 3) b
        by_cases hb : b = a <;> simp [F, hm_cp_single_coord, hb]
      rw [hx]
      exact (hm_cp_projection θ).map_smul _ _
    simpa only [heq] using hv
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    let G : AddSubmonoid (hmSphere → Vec 3) :=
      { carrier := {u | ∃ w ∈ Submodule.span ℝ A,
          ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
            (w t) p = hmWeightedJet P u t p}
        zero_mem' := by
          refine ⟨0, (Submodule.span ℝ A).zero_mem, fun t => ?_⟩
          have hz : ∀ᵐ p ∂(volume : Measure (Vec 2)), ((0 : LinkJetL2 P 0) t) p = 0 := by
            change ∀ᵐ p ∂(volume : Measure (Vec 2)), (0 : _root_.MeasureTheory.Lp _ 2 _) p = 0
            apply Lp.coeFn_zero
          filter_upwards [hz] with p hp
          rw [hp, hm_cp_weighted_zero]
        add_mem' := by
          rintro u u' ⟨w, hw, hwu⟩ ⟨w', hw', hwu'⟩
          refine ⟨w + w', (Submodule.span ℝ A).add_mem hw hw', fun t => ?_⟩
          have hadd : ∀ᵐ p ∂(volume : Measure (Vec 2)),
              ((w + w') t) p = (w t) p + (w' t) p := by
            change ∀ᵐ p ∂(volume : Measure (Vec 2)), (w t + w' t) p = _
            apply Lp.coeFn_add
          filter_upwards [hadd, hwu t, hwu' t] with p hp hpu hpu'
          rw [hp, hpu, hpu', hm_cp_weighted_add] }
    have hharm (a : Fin 3) (d : ℕ) (q : MvPolynomial (Fin 3) ℝ)
        (hd : q.IsHomogeneous d) (hq : MvPolynomial.laplacian q = 0) :
        hm_cp_field a q ∈ G := by
      obtain ⟨w, hw⟩ := hm_cp_realize P a q
      exact ⟨w, Submodule.subset_span ⟨d, q, a, hd, hq, hw⟩, hw⟩
    have hhom (a : Fin 3) (d : ℕ) (q : MvPolynomial (Fin 3) ℝ)
        (hd : q.IsHomogeneous d) : hm_cp_field a q ∈ G := by
      obtain ⟨Q, hQ, hdecomp⟩ := hm_homogeneous_polynomial_harmonic_expansion d q hd
      have hfield : hm_cp_field a q =
          ∑ j ∈ Finset.range (d / 2 + 1), hm_cp_field a (Q j) := by
        funext θ
        conv_lhs => rw [hm_cp_field, hdecomp]
        rw [map_sum, Finset.sum_smul, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        simp only [hm_cp_field, map_mul, map_pow, hm_cp_radial_eval, one_pow, one_mul]
      rw [hfield]
      exact G.sum_mem fun j hj => hharm a _ (Q j) (hQ j hj).1 (hQ j hj).2
    have hpoly (a : Fin 3) (q : MvPolynomial (Fin 3) ℝ) : hm_cp_field a q ∈ G := by
      let degree (e : Fin 3 →₀ ℕ) : ℕ := Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) e
      let degrees : Finset ℕ := q.support.image degree
      let Q (d : ℕ) : MvPolynomial (Fin 3) ℝ :=
        ∑ e ∈ q.support, if degree e = d then MvPolynomial.monomial e (q.coeff e) else 0
      have hQ (d : ℕ) : (Q d).IsHomogeneous d := by
        intro b hb
        change degree b = d
        by_contra hbd
        apply hb
        dsimp only [Q]
        rw [MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro e _
        by_cases he : degree e = d
        · have hbe : b ≠ e := by
            intro h
            subst e
            exact hbd he
          simp [he, MvPolynomial.coeff_monomial, hbe, Ne.symm hbe]
        · simp [he]
      have hq : (∑ d ∈ degrees, Q d) = q := by
        calc
          (∑ d ∈ degrees, Q d) = ∑ e ∈ q.support, MvPolynomial.monomial e (q.coeff e) := by
            dsimp only [Q]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro e he
            rw [Finset.sum_eq_single (degree e)]
            · simp
            · intro d _ hd
              rw [if_neg (Ne.symm hd)]
            · intro hd
              exact (hd (Finset.mem_image.mpr ⟨e, he, rfl⟩)).elim
          _ = q := by
            first
            | exact q.as_sum.symm
            | exact q.as_sum
      have hfield : hm_cp_field a q = ∑ d ∈ degrees, hm_cp_field a (Q d) := by
        funext θ
        conv_lhs => rw [hm_cp_field, ← hq]
        rw [map_sum, Finset.sum_smul, Finset.sum_apply] <;> rfl
      rw [hfield]
      exact G.sum_mem fun d _ => hhom a d (Q d) (hQ d)
    rintro v ⟨F, hv⟩
    let U (θ : hmSphere) : Vec 3 :=
      hmTangentProjection θ
        (WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval (fun b => θ.val b) (F a)))
    have hU : U = ∑ a : Fin 3, hm_cp_field a (F a) := by
      funext θ
      let c (a : Fin 3) : ℝ := MvPolynomial.eval (fun b => θ.val b) (F a)
      have hvec : WithLp.toLp 2 c =
          ∑ a : Fin 3, c a • EuclideanSpace.single a 1 := by
        ext b
        let L : Vec 3 →ₗ[ℝ] ℝ :=
          { toFun := fun x => x b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        change c b = L (∑ a : Fin 3, c a • EuclideanSpace.single a 1)
        rw [map_sum, Finset.sum_eq_single b]
        · rw [map_smul]
          change c b = c b * (EuclideanSpace.single b 1 : Vec 3) b
          simp [hm_cp_single_coord]
        · intro a _ hab
          rw [map_smul]
          change c a * (EuclideanSpace.single a 1 : Vec 3) b = 0
          simp [hm_cp_single_coord, Ne.symm hab]
        · exact fun hb => (hb (Finset.mem_univ b)).elim
      change hm_cp_projection θ (WithLp.toLp 2 c) =
        (∑ a : Fin 3, hm_cp_field a (F a)) θ
      rw [hvec, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => (hm_cp_projection θ).map_smul _ _
    have hm : U ∈ G := by
      rw [hU]
      exact G.sum_mem fun a _ => hpoly a (F a)
    obtain ⟨w, hw, hrepr⟩ := hm
    have hwv : w = v := by
      apply WithLp.ofLp_injective
      funext t
      apply Lp.ext
      filter_upwards [hrepr t, hv t] with p hp hp'
      exact hp.trans hp'.symm
    exact hwv ▸ hw

end

end Schauder
