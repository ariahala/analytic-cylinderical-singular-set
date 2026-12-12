import Schauder.Geometry.Sphere.Spectral.HmAngularGraphEigenvalueOrthogonality
import Schauder.Geometry.Sphere.LowModes.HmTranslationSecondOrderRealization
import Schauder.Geometry.Sphere.LowModes.HmTranslationWeightedTrace

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

set_option maxHeartbeats 800000 in
/-- A nonzero shifted-trace eigenjet is orthogonal to every represented translation value jet. -/
theorem inner_hm_nonzero_eigenjet_translation_eq_zero
    (P : LinkAtlas 2 hmSphere) {u : LinkJetL2 P 2}
    (hu : u ∈ hmTangentSobolevSubspace P 2) {eigenvalue : ℝ}
    (heigenvalue : eigenvalue ≠ 0)
    (htrace : ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      x ∈ P.integrationCell i →
        -(∑ a : Fin 3, (hmJetComponent P u 2 (by decide) i (fun _ => a)) x) -
            (hmJetComponent P u 0 (by decide) i Fin.elim0) x =
          eigenvalue • (hmJetComponent P u 0 (by decide) i Fin.elim0) x)
    (c : Vec 3) {v : LinkJetL2 P 0}
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P (fun θ => hmTangentProjection θ c) t x) :
    ⟪hmLowerJet P (show 0 ≤ 2 by decide) u, v⟫_ℝ = 0 := by
  obtain ⟨w, hw, hwRep⟩ := P.exists_hmTranslation_tangentSobolev_two c
  obtain ⟨T, hT, hsym⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let U : ↥(hmTangentSobolevSubspace P 2) := ⟨u, hu⟩
  let W : ↥(hmTangentSobolevSubspace P 2) := ⟨w, hw⟩
  let idx (i : Fin P.count) : LinkJetIndex P 0 := ⟨0, i, Fin.elim0⟩
  let value (y : LinkJetL2 P 2) (i : Fin P.count) :=
    hmJetComponent P y 0 (Nat.zero_le 2) i Fin.elim0
  let second (y : LinkJetL2 P 2) (i : Fin P.count) (a : Fin 3) :=
    hmJetComponent P y 2 le_rfl i (fun _ => a)

  have hExt (f g : LinkJetL2 P 0)
      (h : ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (f (idx i)) x = (g (idx i)) x) : f = g := by
    apply PiLp.ext
    rintro ⟨j, i, a⟩
    have hj : j = (0 : Fin (0 + 1)) := by
      apply Fin.ext
      have hjlt := j.isLt
      omega
    subst j
    have ha : a = (Fin.elim0 : Fin 0 → Fin 3) := by
      funext k
      exact Fin.elim0 k
    subst a
    exact Lp.ext (h i)
  have hLower (y : LinkJetL2 P 2) (i : Fin P.count) :
      (hmLowerJet P (Nat.zero_le 2) y) (idx i) = value y i :=
    (congrArg (fun z : LinkJetL2 P 0 => z (idx i))
      (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 2) y)).symm
  have hvEq : hmLowerJet P (Nat.zero_le 2) w = v := by
    apply hExt
    intro i
    rw [hLower w i]
    filter_upwards [hwRep ⟨⟨0, by decide⟩, i, Fin.elim0⟩, hv (idx i)] with x hx hy
    exact hx.trans hy.symm

  -- Every completed component vanishes off its chart's integration cell.
  have hFull (i : Fin P.count) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
      -(∑ a, (second u i a) x) - (value u i) x =
        eigenvalue • (value u i) x := by
    have hValueOff : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        x ∉ P.integrationCell i → (value u i) x = 0 :=
      ae_eq_zero_off_integrationCell_hmTangentSobolev P hu
        ⟨⟨0, by decide⟩, i, Fin.elim0⟩
    have hSecondOff (a : Fin 3) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        x ∉ P.integrationCell i → (second u i a) x = 0 :=
      ae_eq_zero_off_integrationCell_hmTangentSobolev P hu
        ⟨⟨2, by decide⟩, i, fun _ => a⟩
    filter_upwards [htrace i, hValueOff, ae_all_iff.mpr hSecondOff]
      with x hcell hval hsecond
    by_cases hx : x ∈ P.integrationCell i
    · exact hcell hx
    · have hsum : (∑ a, (second u i a) x) = 0 := by
        simp only [fun a => hsecond a hx, Finset.sum_const_zero]
      rw [hsum, hval hx, neg_zero, sub_zero, smul_zero]
  have hTU : T U = eigenvalue • hmLowerJet P (Nat.zero_le 2) u := by
    apply hExt
    intro i
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      ((T U) (idx i)) x = (eigenvalue • (hmLowerJet P (Nat.zero_le 2) u) (idx i)) x
    rw [hLower u i]
    filter_upwards [hT U i, hFull i, Lp.coeFn_smul eigenvalue (value u i)]
      with x ht he hs
    exact ht.trans (he.trans hs.symm)

  have hTW : T W = 0 := by
    apply hExt
    intro i
    have hSecondRep (a : Fin 3) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (second w i a) x = hmWeightedJet P (s := 2)
          (fun θ => hmTangentProjection θ c) ⟨⟨2, by decide⟩, i, fun _ => a⟩ x :=
      hwRep ⟨⟨2, by decide⟩, i, fun _ => a⟩
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      ((T W) (idx i)) x = (0 : Lp (Vec 3) 2 (volume : Measure (Vec 2))) x
    filter_upwards [hT W i, hwRep ⟨⟨0, by decide⟩, i, Fin.elim0⟩,
      ae_all_iff.mpr hSecondRep,
      Lp.coeFn_zero (E := Vec 3) (p := 2) (μ := (volume : Measure (Vec 2)))]
      with x ht hval hsecond hz
    have hsum :
        (∑ a, (second w i a) x) = -(value w i) x := by
      calc
        _ = ∑ a : Fin 3, hmWeightedJet P (s := 2)
            (fun θ => hmTangentProjection θ c) ⟨⟨2, by decide⟩, i, fun _ => a⟩ x :=
          Finset.sum_congr rfl (fun a _ => hsecond a)
        _ = -(value w i) x :=
          (P.sum_hmWeightedJet_two_translation c i x).trans
            (congrArg (fun z : Vec 3 => -z) hval.symm)
    change ((T W) (idx i)) x =
      -(∑ a, (second w i a) x) - (value w i) x at ht
    rw [ht, hsum, neg_neg, sub_self]
    exact hz.symm

  have hpair := hsym U W
  change ⟪T U, hmLowerJet P (Nat.zero_le 2) w⟫_ℝ =
    ⟪hmLowerJet P (Nat.zero_le 2) u, T W⟫_ℝ at hpair
  rw [hTU, hvEq, hTW, real_inner_smul_left, inner_zero_right] at hpair
  exact (mul_eq_zero.mp hpair).resolve_left heigenvalue

end Schauder
