import Schauder.Geometry.Sphere.Jacobi.HmAngularFullChartGraph
import Schauder.Geometry.Sphere.Spectral.HmHighDegreeDiagonalBound

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

private def hmGapComponent (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (j : ℕ) (hj : j ≤ s) (i : Fin P.count) (a : Fin j → Fin 3) :
    HmSobolev P s →ₗ[ℝ] Lp (Vec 3) 2 (volume : Measure (Vec 2)) where
  toFun u := hmJetComponent P u.val j hj i a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate a weighted finite sum after applying a chart component map. -/
private theorem hmGap_ae_component_sum {ι E : Type*}
    [AddCommMonoid E] [Module ℝ E]
    (T : E →ₗ[ℝ] Lp (Vec 3) 2 (volume : Measure (Vec 2)))
    (S : Finset ι) (c : ι → ℝ) (f : ι → E) :
    ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (T (∑ i ∈ S, c i • f i)) x = ∑ i ∈ S, c i • (T (f i)) x := by
  classical
  simp only [map_sum, map_smul]
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.coeFn_zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [
      Lp.coeFn_add (c i • T (f i)) (∑ j ∈ S, c j • T (f j)),
      Lp.coeFn_smul (c i) (T (f i)), ih] with x hadd hsmul hsum
    exact hadd.trans (congrArg₂ (fun v w : Vec 3 => v + w) hsmul hsum)

/-- The shifted angular graph has lower bound four on finite orthonormal sums of degree-at-least-two graph eigenmodes. -/
theorem hm_finite_high_graph_gap {N : ℕ} (P : LinkAtlas 2 hmSphere)
    (degree : Fin N → ℕ) (hdegree : ∀ i, 2 ≤ degree i)
    (u : Fin N → HmSobolev P 2) (b : Fin N → HmSobolev P 0)
    (hb : Orthonormal ℝ (fun i => (b i).val))
    (hvalue : ∀ i,
      hmLowerJet P (show 0 ≤ 2 by decide) (u i).val = (b i).val)
    (hgraph : ∀ i, has_hm_angular_image P (s := 0) (u i)
      (((degree i : ℝ) * ((degree i : ℝ) + 1) - 2) • b i))
    (c : Fin N → ℝ) :
    let U : HmSobolev P 2 := Finset.univ.sum (fun i => c i • u i)
    let V : HmSobolev P 0 := Finset.univ.sum (fun i =>
      (c i * ((degree i : ℝ) * ((degree i : ℝ) + 1) - 2)) • b i)
    let U₀ := hmLowerJet P (show 0 ≤ 2 by decide) U.val
    has_hm_angular_image P (s := 0) U V ∧
      4 * ‖U₀‖ ^ 2 ≤ ⟪U₀, V.val⟫_ℝ := by
  classical
  intro U V U₀
  let eigenvalue : Fin N → ℝ := fun i =>
    (degree i : ℝ) * ((degree i : ℝ) + 1) - 2
  let w : Fin N → HmSobolev P 0 := fun i => eigenvalue i • b i
  have hV : V = ∑ j : Fin N, c j • w j := by
    change (∑ j : Fin N, (c j * eigenvalue j) • b j) = _
    simp only [w, mul_smul]
  constructor
  · apply (has_hm_angular_image_iff_ae_full_chart P U V).2
    intro i
    let inputValue := hmGapComponent P (s := 2) 0 (Nat.zero_le 2) i Fin.elim0
    let outputValue := hmGapComponent P (s := 0) 0 (Nat.zero_le 0) i Fin.elim0
    let second (a : Fin 3) :=
      hmGapComponent P (s := 2) 2 (le_refl 2) i (fun _ => a)
    have hmode : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ j : Fin N,
        (outputValue (w j)) x =
          -(∑ a : Fin 3, (second a (u j)) x) - (inputValue (u j)) x := by
      apply ae_all_iff.mpr
      intro j
      exact (has_hm_angular_image_iff_ae_full_chart P (u j) (w j)).1 (hgraph j) i
    have htrace : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        (second a U) x = ∑ j : Fin N, c j • (second a (u j)) x := by
      apply ae_all_iff.mpr
      intro a
      exact hmGap_ae_component_sum (second a) Finset.univ c u
    have hinput : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (inputValue U) x = ∑ j : Fin N, c j • (inputValue (u j)) x :=
      hmGap_ae_component_sum inputValue Finset.univ c u
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (outputValue V) x = -(∑ a : Fin 3, (second a U) x) - (inputValue U) x
    rw [hV]
    filter_upwards [hmGap_ae_component_sum outputValue Finset.univ c w,
      hinput, htrace, hmode] with x hv hu ht hm
    rw [hv, hu]
    simp_rw [ht]
    calc
      (∑ j : Fin N, c j • (outputValue (w j)) x) =
          ∑ j : Fin N,
            (-(∑ a : Fin 3, c j • (second a (u j)) x) -
              c j • (inputValue (u j)) x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j, smul_sub, smul_neg, Finset.smul_sum]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
  · have hU₀ : U₀ = ∑ i : Fin N, c i • (b i).val := by
      let lower : HmSobolev P 2 →ₗ[ℝ] LinkJetL2 P 0 :=
        (hmLowerJet P (show 0 ≤ 2 by decide)).comp (hmHighSobolevSubspace P 2).subtype
      change lower (∑ i : Fin N, c i • u i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change c i • hmLowerJet P (show 0 ≤ 2 by decide) (u i).val = _
      rw [hvalue i]
    have hVval : V.val = ∑ i : Fin N, (c i * eigenvalue i) • (b i).val := by
      let incl := (hmHighSobolevSubspace P 0).subtype
      change incl (∑ i : Fin N, (c i * eigenvalue i) • b i) =
        ∑ i : Fin N, (c i * eigenvalue i) • incl (b i)
      simp only [map_sum, map_smul]
    have hinner (i j : Fin N) :
        ⟪(b i).val, (b j).val⟫_ℝ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hb.norm_eq_one i, one_pow]
      · rw [if_neg hij]
        exact hb.2 hij
    have hpair (d e : Fin N → ℝ) :
        ⟪∑ i : Fin N, d i • (b i).val, ∑ j : Fin N, e j • (b j).val⟫_ℝ =
          ∑ i : Fin N, d i * e i := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, hinner, if_pos rfl, mul_one]
      · intro j _ hji
        simp only [real_inner_smul_left, real_inner_smul_right, hinner,
          if_neg (Ne.symm hji), mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hnorm : ‖U₀‖ ^ 2 = ∑ i : Fin N, (c i) ^ 2 := by
      rw [hU₀, ← real_inner_self_eq_norm_sq, hpair]
      simp only [pow_two]
    have henergy : ⟪U₀, V.val⟫_ℝ = ∑ i : Fin N, eigenvalue i * (c i) ^ 2 := by
      rw [hU₀, hVval, hpair]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hnorm, henergy]
    exact hm_high_degree_diagonal_bound Finset.univ degree c (fun i _ => hdegree i)

end

end Schauder
