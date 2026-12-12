import Schauder.Geometry.Link.Jacobi.LinkJacobiChartCoefficients
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! Smooth extensions of the coefficients in the local Jacobi system. -/

namespace Schauder

open Filter Set
open scoped ContDiff InnerProductSpace Topology BigOperators

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem contDiffOn_chartDensity (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  rw [contDiffOn_infty]
  intro m p hp
  apply ContDiffAt.contDiffWithinAt
  let x := A.param i
  have hg (a b : Fin l) :
      ContDiffAt ℝ m (fun q => linkChartMetric x q a b) p := by
    change ContDiffAt ℝ m (fun q => ⟪linkChartVector x a q, linkChartVector x b q⟫_ℝ) p
    have hX (a : Fin l) : ContDiffAt ℝ m (linkChartVector x a) p :=
      (((A.smooth_param i (m + 1)).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right
        (by simp)).clm_apply contDiffAt_const
    exact (hX a).inner ℝ (hX b)
  have hdet : ContDiffAt ℝ m (fun q => (linkChartMetric x q).det) p := by
    simp only [Matrix.det_apply', Units.smul_def, zsmul_eq_mul]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    suffices hprod : ∀ t : Finset (Fin l),
        ContDiffAt ℝ m (fun q => ∏ a ∈ t, linkChartMetric x q (σ a) a) p from hprod Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hg (σ a) a).mul ih
  exact hdet.sqrt (A.posDef_chartMetric hp).det_pos.ne'

private theorem linkCoord_sum {ι : Type*} (s : Finset ι) (v : ι → Vec d) (j : Fin d) :
    (∑ a ∈ s, v a) j = ∑ a ∈ s, v a j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v s

private theorem linkCoord_apply (L : Vec d →L[ℝ] Vec d) (v : Vec d) (j : Fin d) :
    L v j = ∑ b : Fin d, (L (EuclideanSpace.single b 1)) j * v b := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  nth_rw 1 [← B.sum_repr v]
  rw [map_sum, linkCoord_sum]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, B]
  exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)

theorem LinkAtlas.exists_smooth_weighted_jacobi_chart_coefficients (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hsource : K ⊆ (A.param i).source)
    (shift κ : ℝ) :
    ∃ (a : (Fin 2 → Fin l) → Vec l → ℝ)
      (b : Fin d → Fin l → Fin d → Vec l → ℝ)
      (c : Fin d → Fin d → Vec l → ℝ),
      (∀ I, ContDiff ℝ ∞ (a I)) ∧ (∀ j q k, ContDiff ℝ ∞ (b j q k)) ∧
      (∀ j k, ContDiff ℝ ∞ (c j k)) ∧
      (∀ I p, p ∈ K → a I p = Real.sqrt (linkChartMetric (A.param i) p).det *
        (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1)) ∧
      ∀ (U V : SmoothNormalSection A)
        (_hV : ∀ (q : (A.param i).source), (V.val (A.param i q.val)).val =
          shift • (U.val (A.param i q.val)).val - linkJacobiAt A U i q)
        (p : Vec l) (_hp : p ∈ K) (j : Fin d),
        let f (q : Vec l) := (U.val (A.param i q)).val
        (∑ I : Fin 2 → Fin l, a I p * chartPartial (I 0) (chartPartial (I 1) f) p j) -
          (∑ q : Fin l, ∑ k : Fin d, b j q k p * chartPartial q f p k) -
          (∑ k : Fin d, c j k p * f p k) =
          Real.sqrt (linkChartMetric (A.param i) p).det * (κ * f p j - ((V.val (A.param i p)).val) j) := by
  let e := A.param i
  let D (p : Vec l) := Real.sqrt (linkChartMetric e p).det
  let J₁ := linkJacobiChartFirstCoefficient A i
  let J₀ := linkJacobiChartZeroCoefficient A i
  let δ (j k : Fin d) : ℝ := if j = k then 1 else 0
  have hD : ContDiffOn ℝ ∞ D e.source := contDiffOn_chartDensity A i
  obtain ⟨χ, hχ, _, hχ1, _, hχs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one e.open_source hsource
  let a (I : Fin 2 → Fin l) (p : Vec l) := χ p * (D p * (linkChartMetric e p)⁻¹ (I 0) (I 1))
  let b (j : Fin d) (q : Fin l) (k : Fin d) (p : Vec l) :=
    χ p * (D p * -J₁ q p (EuclideanSpace.single k 1) j)
  let c (j k : Fin d) (p : Vec l) :=
    χ p * (D p * ((shift - κ) * δ j k - J₀ p (EuclideanSpace.single k 1) j))
  have ha (I : Fin 2 → Fin l) :
      ContDiffOn ℝ ∞ (fun p => (linkChartMetric e p)⁻¹ (I 0) (I 1)) e.source := by
    rw [contDiffOn_infty]
    exact fun m p hp => (A.contDiffAt_chartMetric_inv hp m (I 0) (I 1)).contDiffWithinAt
  have hb (j : Fin d) (q : Fin l) (k : Fin d) :
      ContDiffOn ℝ ∞ (fun p => J₁ q p (EuclideanSpace.single k 1) j) e.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
      ((A.contDiffOn_linkJacobiChartFirstCoefficient hsphere i q).clm_apply contDiffOn_const)
  have hc (j k : Fin d) :
      ContDiffOn ℝ ∞ (fun p => J₀ p (EuclideanSpace.single k 1) j) e.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
      ((A.contDiffOn_linkJacobiChartZeroCoefficient hsphere i).clm_apply contDiffOn_const)
  have hext {f : Vec l → ℝ} (hf : ContDiffOn ℝ ∞ f e.source) :
      ContDiff ℝ ∞ (fun p => χ p * f p) :=
    hf.contDiff_smul_of_tsupport_subset e.open_source hχ.contDiffOn hχs
  have hone (p : Vec l) (hp : p ∈ K) : χ p = 1 :=
    (show χ =ᶠ[𝓝 p] (fun _ => 1) from hχ1 p hp).eq_of_nhds
  refine ⟨a, b, c, fun I => hext (hD.mul (ha I)), fun j q k => hext (hD.mul (hb j q k).neg),
    fun j k => hext (hD.mul (contDiffOn_const.sub (hc j k))),
    fun I p hp => by simp [a, D, e, hone p hp], ?_⟩
  intro U V hV p hp j f
  have hχp : χ p = 1 := hone p hp
  let P : e.source := ⟨p, hsource hp⟩
  have hv := congrArg (fun v : Vec d => v j) (hV P)
  have hJ := congrArg (fun v : Vec d => v j)
    (A.linkJacobiAt_eq_chart_differential_operator hsphere U i P)
  change ((V.val (e p)).val) j = _ at hv
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv
  change linkJacobiAt A U i P j =
    ((∑ I : Fin 2 → Fin l, (linkChartMetric e p)⁻¹ (I 0) (I 1) •
      chartPartial (I 0) (chartPartial (I 1) f) p) +
      (∑ q : Fin l, J₁ q p (chartPartial q f p)) + J₀ p (f p)) j at hJ
  simp only [PiLp.add_apply, linkCoord_sum, PiLp.smul_apply, smul_eq_mul] at hJ
  rw [hJ] at hv
  have hδ : (∑ k : Fin d, δ j k * f p k) = f p j := by
    classical
    simp [δ, Finset.sum_ite_eq]
  have haSum :
      (∑ I : Fin 2 → Fin l, a I p * chartPartial (I 0) (chartPartial (I 1) f) p j) =
        D p * ∑ I : Fin 2 → Fin l, (linkChartMetric e p)⁻¹ (I 0) (I 1) *
          chartPartial (I 0) (chartPartial (I 1) f) p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp [a, hχp, mul_assoc]
  have hbSum :
      (∑ q : Fin l, ∑ k : Fin d, b j q k p * chartPartial q f p k) =
        D p * -(∑ q : Fin l, J₁ q p (chartPartial q f p) j) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [linkCoord_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b, hχp, one_mul]
    ring
  have hcSum :
      (∑ k : Fin d, c j k p * f p k) =
        D p * ((shift - κ) * f p j - J₀ p (f p) j) := by
    rw [← hδ, linkCoord_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, hχp, one_mul]
    ring
  change _ = D p * (κ * f p j - ((V.val (e p)).val) j)
  rw [haSum, hbSum, hcSum, hv]
  change _ = D p * (κ * f p j - (shift * f p j - _))
  ring

end Schauder
