import Schauder.Geometry.Sphere.Spectral.HmHighGradientEigenjetRealization
import Schauder.Geometry.Sphere.LowModes.HmRepresentedRotationGraph
import Schauder.Geometry.Sphere.Sobolev.HmSmoothAmbientTangentSecondOrderRealization
import Schauder.Geometry.Sphere.Spectral.HmNonzeroEigenjetHigh

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

open private hm_polynomial_hasFDerivAt_coordinates from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval

noncomputable section

-- Use the same formal ambient Laplacian as the checked gradient realization.
local notation "MvPolynomial.laplacian" =>
  (fun q : MvPolynomial (Fin 3) ℝ =>
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i q))

private theorem hm_rotatedGradient_eval_contDiff (q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (fun x : Vec 3 => MvPolynomial.eval (fun i => x i) q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
      simpa only [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ ⊤ (fun _ : Vec 3 => r))
  | add q r hq hr => simpa only [map_add] using hq.add hr
  | mul_X q i hq =>
      let coord : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj i
      have hi : ContDiff ℝ ⊤ (fun x : Vec 3 => x i) := coord.contDiff
      simpa only [map_mul, MvPolynomial.eval_X] using hq.mul hi

private theorem hm_rotatedGradient_eval_trace_zero (q : MvPolynomial (Fin 3) ℝ)
    (hq : MvPolynomial.laplacian q = 0) :
    let f : Vec 3 → ℝ := fun x => MvPolynomial.eval (fun j => x j) q
    let e : Fin 3 → Vec 3 := fun i => EuclideanSpace.single i 1
    ∀ x : Vec 3, (∑ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i)) = 0 := by
  intro f e x
  have hcoord (r : MvPolynomial (Fin 3) ℝ) (y : Vec 3) (i : Fin 3) :
      fderiv ℝ (fun z : Vec 3 => MvPolynomial.eval (fun j => z j) r) y (e i) =
        MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i r) := by
    obtain ⟨D, hD, hDcoord⟩ := hm_polynomial_hasFDerivAt_coordinates r y
    rw [hD.fderiv]
    exact hDcoord i
  calc
    _ = ∑ i : Fin 3, MvPolynomial.eval (fun j => x j)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (fun y : Vec 3 => fderiv ℝ f y (e i)) =
          (fun y : Vec 3 => MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i q)) :=
        funext fun y => hcoord q y i
      rw [heq, hcoord]
    _ = 0 := by
      simpa only [map_sum, map_zero] using
        congrArg (MvPolynomial.eval (fun j => x j)) hq

private theorem hm_rotatedGradient_rotation_smul (θ : hmSphere) (c : ℝ) (a : Vec 3) :
    hmRotationMode (c • a) θ = c • hmRotationMode a θ := by
  ext j
  fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem hm_rotatedGradient_weighted_zero_on_cell
    (P : LinkAtlas 2 hmSphere) {s : ℕ} (W : hmSphere → Vec 3)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ P.integrationCell i) :
    hmWeightedJet P (s := s) W ⟨0, i, Fin.elim0⟩ p =
      Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • W (P.param i p) := by
  change hmWeightedJet P (s := s) W ⟨⟨0, Nat.zero_lt_succ s⟩, i, Fin.elim0⟩ p =
    Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • W (P.param i p)
  dsimp only [hmWeightedJet]
  rw [Set.indicator_of_mem hp]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, hmChartJet,
    Fintype.sum_unique] <;> rfl

private theorem hm_rotatedGradient_zero_index (P : LinkAtlas 2 hmSphere)
    (t : LinkJetIndex P 0) : ∃ i : Fin P.count, t = ⟨0, i, Fin.elim0⟩ := by
  obtain ⟨j, i, a⟩ := t
  have hj : j = 0 := by
    apply Fin.ext
    have hlt := j.isLt
    change j.val = 0
    omega
  subst j
  have ha : a = (Fin.elim0 : Fin 0 → Fin 3) := funext fun k => Fin.elim0 k
  subst a
  exact ⟨i, rfl⟩

private theorem hm_rotatedGradient_lower_rep
    (P : LinkAtlas 2 hmSphere) (z : LinkJetL2 P 2) (W : hmSphere → Vec 3)
    (hz : ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (z t) p = hmWeightedJet P W t p) :
    ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (hmLowerJet P (Nat.zero_le 2) z t) p = hmWeightedJet P W t p := by
  intro t
  obtain ⟨i, rfl⟩ := hm_rotatedGradient_zero_index P t
  have hcomp :
      hmLowerJet P (Nat.zero_le 2) z ⟨0, i, Fin.elim0⟩ =
        hmJetComponent P z 0 (Nat.zero_le 2) i Fin.elim0 :=
    (congrArg (fun y : LinkJetL2 P 0 => y ⟨0, i, Fin.elim0⟩)
      (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 2) z)).symm
  rw [hcomp]
  exact hz ⟨0, i, Fin.elim0⟩

private theorem hm_rotatedGradient_scale_rep
    (P : LinkAtlas 2 hmSphere) (z : LinkJetL2 P 0) (W : hmSphere → Vec 3) (c : ℝ)
    (hz : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (z t) p = hmWeightedJet P W t p) :
    ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((c • z) t) p = hmWeightedJet P (fun θ => c • W θ) t p := by
  intro t
  obtain ⟨i, rfl⟩ := hm_rotatedGradient_zero_index P t
  let k : LinkJetIndex P 0 := ⟨⟨0, Nat.zero_lt_succ 0⟩, i, Fin.elim0⟩
  change ∀ᵐ p ∂(volume : Measure (Vec 2)),
    (c • z k) p = hmWeightedJet P (fun θ => c • W θ) k p
  filter_upwards [Lp.coeFn_smul c (z k), hz k] with p hp₁ hp₂
  change (c • z k) p = c • (z k) p at hp₁
  rw [hp₁, hp₂]
  by_cases hp : p ∈ P.integrationCell i
  · change c • hmWeightedJet P (s := 0) W ⟨0, i, Fin.elim0⟩ p =
      hmWeightedJet P (s := 0) (fun θ => c • W θ) ⟨0, i, Fin.elim0⟩ p
    rw [hm_rotatedGradient_weighted_zero_on_cell P W i p hp,
      hm_rotatedGradient_weighted_zero_on_cell P (fun θ => c • W θ) i p hp]
    exact smul_comm _ _ _
  · simp [k, hmWeightedJet, hp]

set_option maxHeartbeats 1000000 in
theorem LinkAtlas.exists_hmHighRotatedGradientEigenjet
    (P : LinkAtlas 2 hmSphere) (degree : ℕ) (hdegree : 2 ≤ degree)
    (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous degree)
    (hLap : MvPolynomial.laplacian F = 0) :
    let u : hmSphere → Vec 3 := fun θ =>
      hmRotationMode (WithLp.toLp 2 (fun i : Fin 3 =>
        MvPolynomial.eval (fun j : Fin 3 => θ.val j) (MvPolynomial.pderiv i F))) θ
    let eigenvalue : ℝ := (degree : ℝ) * ((degree : ℝ) + 1) - 2
    ∃ (w : HmSobolev P 2) (v : HmSobolev P 0),
      (∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (w.val t) p = hmWeightedJet P u t p) ∧
      v.val = eigenvalue • hmLowerJet P (show 0 ≤ 2 by decide) w.val ∧
      has_hm_angular_image P (s := 0) w v := by
  intro u eigenvalue
  let f : Vec 3 → ℝ := fun x => MvPolynomial.eval (fun j => x j) F
  let e : Fin 3 → Vec 3 := fun i => EuclideanSpace.single i 1
  let g (x : Vec 3) : Vec 3 :=
    WithLp.toLp 2 (fun i : Fin 3 =>
      MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i F))
  let W (θ : hmSphere) : Vec 3 :=
    hmTangentProjection θ (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f θ.val (e i)))
  have hcoord (x : Vec 3) (i : Fin 3) : fderiv ℝ f x (e i) = g x i := by
    obtain ⟨D, hD, hDcoord⟩ := hm_polynomial_hasFDerivAt_coordinates F x
    change fderiv ℝ (fun y : Vec 3 => MvPolynomial.eval (fun j => y j) F) x (e i) = _
    rw [hD.fderiv]
    exact hDcoord i
  have hW (θ : hmSphere) : W θ = hmTangentProjection θ (g θ.val) := by
    apply congrArg (hmTangentProjection θ)
    ext i
    exact hcoord θ.val i
  have hrot : (fun θ => hmRotationMode (W θ) θ) = u := by
    funext θ
    rw [hW]
    change hmRotationMode (hmTangentProjection θ (g θ.val)) θ =
      hmRotationMode (g θ.val) θ
    -- The radial projection term is parallel to θ, so it drops out.
    ext i
    fin_cases i <;>
      simp [hmRotationMode, hmTangentProjection, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring

  have hf : ∀ n : ℕ, ContDiff ℝ n f :=
    fun _ => (hm_rotatedGradient_eval_contDiff F).of_le le_top
  obtain ⟨htanModes, hsmoothModes⟩ := hm_ambient_gradient_modes_tangent_and_chart_smooth P f hf
  have hWtan (θ : hmSphere) : ⟪W θ, θ.val⟫_ℝ = 0 := (htanModes θ).1
  have hWsmooth (i : Fin P.count) (n : ℕ) :
      ContDiffOn ℝ n (fun p => W ((P.param i) p)) (P.param i).source :=
    (hsmoothModes i n).1

  -- Use gradient × x, the negative of x × gradient, on the ambient space.
  let cross (x : Vec 3) : Fin 3 → ℝ :=
    ![g x 1 * x 2 - g x 2 * x 1,
      g x 2 * x 0 - g x 0 * x 2,
      g x 0 * x 1 - g x 1 * x 0]
  let U (x : Vec 3) : Vec 3 := WithLp.toLp 2 (cross x)
  let assemble : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU : ContDiff ℝ ⊤ U := by
    have hg (i : Fin 3) : ContDiff ℝ ⊤ (fun x => g x i) :=
      hm_rotatedGradient_eval_contDiff (MvPolynomial.pderiv i F)
    have hx (i : Fin 3) : ContDiff ℝ ⊤ (fun x : Vec 3 => x i) := by
      let coord : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj i
      change ContDiff ℝ ⊤ (⇑coord)
      exact coord.contDiff
    change ContDiff ℝ ⊤ (⇑assemble.toContinuousLinearMap ∘ cross)
    apply assemble.toContinuousLinearMap.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact ((hg 1).mul (hx 2)).sub ((hg 2).mul (hx 1))
    · exact ((hg 2).mul (hx 0)).sub ((hg 0).mul (hx 2))
    · exact ((hg 0).mul (hx 1)).sub ((hg 1).mul (hx 0))
  have hUθ (θ : hmSphere) : U θ.val = u θ := by
    ext i
    fin_cases i <;> rfl
  have hUtan (θ : hmSphere) : ⟪U θ.val, θ.val⟫_ℝ = 0 := by
    have hinner (a b : Vec 3) :
        ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      first
      | rw [PiLp.inner_apply]
        simp [Fin.sum_univ_three, mul_comm] <;> ring
      | simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three, mul_comm] <;> ring
    rw [hUθ, hinner]
    change hmRotationMode (g θ.val) θ 0 * θ.val 0 +
      hmRotationMode (g θ.val) θ 1 * θ.val 1 +
      hmRotationMode (g θ.val) θ 2 * θ.val 2 = 0
    simp [hmRotationMode] <;> ring
  obtain ⟨z, hz, hzrep⟩ := P.exists_hmTangentSobolev_two_of_smooth_ambient U hU hUtan
  rw [show (fun θ : hmSphere => U θ.val) = u from funext hUθ] at hzrep

  have hweighted (i : Fin P.count) (p : Vec 2) (hp : p ∈ P.integrationCell i) :
      -(∑ a : Fin 3, hmWeightedJet P (s := 2) u ⟨⟨2, by decide⟩, i, fun _ => a⟩ p) -
        hmWeightedJet P (s := 2) u ⟨0, i, Fin.elim0⟩ p =
        eigenvalue • hmWeightedJet P (s := 2) u ⟨0, i, Fin.elim0⟩ p := by
    let θ : hmSphere := P.param i p
    let value (V : hmSphere → Vec 3) := hmWeightedJet P (s := 2) V ⟨0, i, Fin.elim0⟩ p
    let shifted (V : hmSphere → Vec 3) :=
      -(∑ a : Fin 3, hmWeightedJet P (s := 2) V ⟨⟨2, by decide⟩, i, fun _ => a⟩ p) -
        value V
    have hg : shifted W = eigenvalue • value W :=
      P.hm_high_gradient_weighted_trace_eigenvalue degree hdegree F hF
        (hm_rotatedGradient_eval_trace_zero F hLap) i p hp
    have hr : shifted (fun η => hmRotationMode (W η) η) =
        hmRotationMode (shifted W) θ :=
      P.hmShiftedWeightedTrace_rotate W hWtan i p hp
    rw [hrot] at hr
    let weight := Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det)
    have hvalue (V : hmSphere → Vec 3) : value V = weight • V θ :=
      hm_rotatedGradient_weighted_zero_on_cell P V i p hp
    have hθ : hmRotationMode (W θ) θ = u θ := congrFun hrot θ
    change shifted u = eigenvalue • value u
    rw [hr, hg, hvalue W, hvalue u]
    simp only [hm_rotatedGradient_rotation_smul, hθ]

  have htrace (i : Fin P.count) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      p ∈ P.integrationCell i →
        -(∑ a : Fin 3, (hmJetComponent P z 2 (Nat.le_refl 2) i (fun _ => a)) p) -
          (hmJetComponent P z 0 (Nat.zero_le 2) i Fin.elim0) p =
        eigenvalue • (hmJetComponent P z 0 (Nat.zero_le 2) i Fin.elim0) p := by
    have hdiag : ∀ᵐ p ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        (hmJetComponent P z 2 (Nat.le_refl 2) i (fun _ => a)) p =
          hmWeightedJet P (s := 2) u ⟨⟨2, by decide⟩, i, fun _ => a⟩ p :=
      ae_all_iff.mpr fun a => hzrep ⟨⟨2, by decide⟩, i, fun _ => a⟩
    have hvalue : ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (hmJetComponent P z 0 (Nat.zero_le 2) i Fin.elim0) p =
          hmWeightedJet P (s := 2) u ⟨0, i, Fin.elim0⟩ p :=
      hzrep ⟨0, i, Fin.elim0⟩
    filter_upwards [hvalue, hdiag] with p hp₀ hp₂
    intro hp
    simpa only [hp₀, hp₂] using hweighted i p hp
  have hgap : 4 ≤ eigenvalue := by
    have hd : (2 : ℝ) ≤ (degree : ℝ) := by exact_mod_cast hdegree
    have hprod := mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ (degree : ℝ) + 3 by linarith only [hd])
    change 4 ≤ (degree : ℝ) * ((degree : ℝ) + 1) - 2
    nlinarith only [hprod]
  have hne : eigenvalue ≠ 0 := by linarith only [hgap]
  have hzHigh : z ∈ hmHighSobolevSubspace P 2 :=
    hm_mem_highSobolevSubspace_of_nonzero_eigenjet P ⟨z, hz⟩ hne htrace

  let lower := hmLowerJet P (Nat.zero_le 2) z
  have hlowerRep := hm_rotatedGradient_lower_rep P z u hzrep
  have hlowerTan : lower ∈ hmTangentSobolevSubspace P 0 := by
    have huTan (θ : hmSphere) : ⟪u θ, θ.val⟫_ℝ = 0 := by
      rw [← hUθ θ]
      exact hUtan θ
    have huSmooth (i : Fin P.count) (n : ℕ) :
        ContDiffOn ℝ n (fun p => u ((P.param i) p)) (P.param i).source := by
      have hUn : ContDiff ℝ n U := hU.of_le le_top
      have hcomp : ContDiffOn ℝ n (fun p => U ((P.param i p).val)) (P.param i).source :=
        hUn.comp_contDiffOn (P.smooth_param i n)
      simpa only [hUθ] using hcomp
    unfold hmTangentSobolevSubspace
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨u, huTan, huSmooth, hlowerRep⟩
  have hlowerId : hmLowerJet P (Nat.zero_le 0) lower = lower := by
    have hcomp (t : LinkJetIndex P 0) : hmLowerJet P (Nat.zero_le 0) lower t = lower t := by
      obtain ⟨i, rfl⟩ := hm_rotatedGradient_zero_index P t
      rfl
    exact congrArg (WithLp.toLp 2) (funext hcomp)
  have hlowerHigh : lower ∈ hmHighSobolevSubspace P 0 := by
    refine ⟨hlowerTan, ?_⟩
    change hmLowerJet P (Nat.zero_le 0) lower ∈ (Submodule.span ℝ (hmLowJets P))ᗮ
    rw [hlowerId]
    exact hzHigh.2

  obtain ⟨wG, vG, hwG, hlowG, hgraphG⟩ :=
    P.exists_hmHighGradientEigenjet degree hdegree F hF hLap
  have hvG : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((eigenvalue • vG).val t) p = hmWeightedJet P (fun θ => eigenvalue • W θ) t p := by
    change ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((eigenvalue • vG.val) t) p = hmWeightedJet P (fun θ => eigenvalue • W θ) t p
    rw [← hlowG]
    exact hm_rotatedGradient_scale_rep P _ W eigenvalue
      (hm_rotatedGradient_lower_rep P wG.val W hwG)

  let w : HmSobolev P 2 := ⟨z, hzHigh⟩
  let v₀ : HmSobolev P 0 := ⟨lower, hlowerHigh⟩
  let v : HmSobolev P 0 := eigenvalue • v₀
  have hwRot : ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (w.val t) p = hmWeightedJet P (fun θ => hmRotationMode (W θ) θ) t p := by
    rw [hrot]
    exact hzrep
  have hrotScaled : (fun θ => hmRotationMode (eigenvalue • W θ) θ) =
      (fun θ => eigenvalue • u θ) := by
    funext θ
    rw [hm_rotatedGradient_rotation_smul]
    exact congrArg (fun a : Vec 3 => eigenvalue • a) (congrFun hrot θ)
  have hvRot : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v.val t) p = hmWeightedJet P (fun θ => hmRotationMode (eigenvalue • W θ) θ) t p := by
    rw [hrotScaled]
    exact hm_rotatedGradient_scale_rep P lower u eigenvalue hlowerRep
  refine ⟨w, v, hzrep, rfl, ?_⟩
  exact has_hm_angular_image_rotate_of_represented P hWtan hWsmooth
    hwG hvG hwRot hvRot hgraphG

end

end Schauder
