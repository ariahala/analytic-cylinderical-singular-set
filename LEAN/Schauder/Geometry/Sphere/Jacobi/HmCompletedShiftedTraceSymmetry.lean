import Schauder.Geometry.Sphere.Jacobi.HmShiftedTraceValueCLM
import Schauder.Geometry.Sphere.Jacobi.HmSmoothRepresentedTraceSymmetry
import Schauder.Geometry.Sphere.Sobolev.HmTangentJetCellSupport
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-- The order-zero jet has exactly one component per chart. -/
private def hmValueChartEquiv (P : LinkAtlas 2 hmSphere) :
    Fin P.count ≃ LinkJetIndex P 0 where
  toFun i := ⟨0, i, Fin.elim0⟩
  invFun t := t.2.1
  left_inv _ := rfl
  right_inv := by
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
    rfl

private theorem hm_value_inner_eq_sum (P : LinkAtlas 2 hmSphere)
    (u v : LinkJetL2 P 0) :
    ⟪u, v⟫_ℝ =
      ∑ i : Fin P.count, ⟪u (hmValueChartEquiv P i), v (hmValueChartEquiv P i)⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact (Fintype.sum_equiv (hmValueChartEquiv P) _ _ (fun _ => rfl)).symm

private theorem hm_coeFn_sum {ι : Type*} (s : Finset ι)
    (f : ι → Lp (Vec 3) 2 (volume : Measure (Vec 2))) :
    ∀ᵐ x ∂(volume : Measure (Vec 2)), (∑ a ∈ s, f a) x = ∑ a ∈ s, (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := Vec 3) (p := 2)
      (μ := (volume : Measure (Vec 2)))] with x hx
    exact hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with x hx hs
    change (f a + ∑ b ∈ s, f b) x = (f a) x + (∑ b ∈ s, (f b) x)
    calc
      _ = (f a) x + (∑ b ∈ s, f b) x := hx
      _ = _ := congrArg (fun z : Vec 3 => (f a) x + z) hs

set_option maxHeartbeats 800000 in
/-- Cancel the two zeroth-order terms in `L²` before passing to representatives. -/
private theorem hm_shifted_inner_sub_eq_integral
    (u v : Lp (Vec 3) 2 (volume : Measure (Vec 2)))
    (J K : Fin 3 → Lp (Vec 3) 2 (volume : Measure (Vec 2))) :
    ⟪-(∑ a, J a) - u, v⟫_ℝ - ⟪u, -(∑ a, K a) - v⟫_ℝ =
      ∫ x : Vec 2, (⟪u x, ∑ a, (K a) x⟫_ℝ - ⟪∑ a, (J a) x, v x⟫_ℝ) := by
  calc
    _ = ⟪u, ∑ a, K a⟫_ℝ - ⟪∑ a, J a, v⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right]
      abel
    _ = _ := by
      let f : Vec 2 → ℝ := fun x => ⟪u x, (∑ a, K a) x⟫_ℝ
      let g : Vec 2 → ℝ := fun x => ⟪(∑ a, J a) x, v x⟫_ℝ
      have hf : Integrable f (volume : Measure (Vec 2)) :=
        L2.integrable_inner u (∑ a, K a)
      have hg : Integrable g (volume : Measure (Vec 2)) :=
        L2.integrable_inner (∑ a, J a) v
      simp only [L2.inner_def]
      change (∫ x, f x) - (∫ x, g x) = _
      calc
        _ = ∫ x, (f x - g x) := (integral_sub hf hg).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hm_coeFn_sum Finset.univ J, hm_coeFn_sum Finset.univ K]
            with x hJ hK
          dsimp only [f, g]
          rw [hJ, hK]

set_option maxHeartbeats 800000 in
theorem LinkAtlas.exists_hmSymmetricShiftedTraceValueCLM
    (P : LinkAtlas 2 hmSphere) :
    ∃ T : ↥(hmTangentSobolevSubspace P 2) →L[ℝ] LinkJetL2 P 0,
      (∀ (u : ↥(hmTangentSobolevSubspace P 2)) (i : Fin P.count),
        ∀ᵐ x ∂(volume : Measure (Vec 2)),
          (hmJetComponent P (s := 0) (T u) 0 (Nat.zero_le 0) i Fin.elim0) x =
            -(∑ a : Fin 3,
              (hmJetComponent P (s := 2) u.val 2 (by decide) i (fun _ => a)) x) -
            (hmJetComponent P (s := 2) u.val 0 (Nat.zero_le 2) i Fin.elim0) x) ∧
      (∀ u v : ↥(hmTangentSobolevSubspace P 2),
        ⟪T u, hmLowerJet P (show 0 ≤ 2 by decide) v.val⟫_ℝ =
          ⟪hmLowerJet P (show 0 ≤ 2 by decide) u.val, T v⟫_ℝ) := by
  classical
  obtain ⟨T, hT⟩ := P.exists_hmShiftedTraceValueCLM 0
  let S := hmTangentSobolevSubspace P 2
  let L := restrictLinkJetCLM P (Nat.zero_le 2)
  let e := hmValueChartEquiv P
  let value (u : LinkJetL2 P 2) (i : Fin P.count) :=
    hmJetComponent P u 0 (Nat.zero_le 2) i Fin.elim0
  let second (u : LinkJetL2 P 2) (i : Fin P.count) (a : Fin 3) :=
    hmJetComponent P u 2 le_rfl i (fun _ => a)
  have hTchart (u : LinkJetL2 P 2) (i : Fin P.count) :
      (T u) (e i) = -(∑ a, second u i a) - value u i :=
    hT u (e i)
  have hLchart (u : LinkJetL2 P 2) (i : Fin P.count) :
      (L u) (e i) = value u i := rfl
  let G : Set (LinkJetL2 P 2) := {u | ∃ U : hmSphere → Vec 3,
    (∀ θ : hmSphere, ⟪U θ, θ.val⟫_ℝ = 0) ∧
    (∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => U ((P.param i) p)) (P.param i).source) ∧
    ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (u t) x = hmWeightedJet P U t x}
  have hcore (u v : LinkJetL2 P 2) (hu : u ∈ G) (hv : v ∈ G) :
      ⟪T u, L v⟫_ℝ = ⟪L u, T v⟫_ℝ := by
    obtain ⟨U, hU, hUs, hUrep⟩ := hu
    obtain ⟨V, hV, hVs, hVrep⟩ := hv
    apply sub_eq_zero.mp
    rw [hm_value_inner_eq_sum P (T u) (L v),
      hm_value_inner_eq_sum P (L u) (T v), ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin P.count, ∫ x : Vec 2,
          (⟪(value u i) x, ∑ a, (second v i a) x⟫_ℝ -
            ⟪∑ a, (second u i a) x, (value v i) x⟫_ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ⟪(T u) (e i), (L v) (e i)⟫_ℝ -
          ⟪(L u) (e i), (T v) (e i)⟫_ℝ = _
        rw [hTchart u i, hTchart v i, hLchart u i, hLchart v i]
        exact hm_shifted_inner_sub_eq_integral (value u i) (value v i)
          (second u i) (second v i)
      _ = 0 := hm_represented_trace_skew_integral_eq_zero P hU hV hUs hVs u v hUrep hVrep

  -- For a fixed second argument, the pairing identity defines a closed submodule.
  have hextend (v : LinkJetL2 P 2)
      (hv : ∀ u ∈ G, ⟪T u, L v⟫_ℝ = ⟪L u, T v⟫_ℝ)
      (u : LinkJetL2 P 2) (hu : u ∈ S) :
      ⟪T u, L v⟫_ℝ = ⟪L u, T v⟫_ℝ := by
    let W : Submodule ℝ (LinkJetL2 P 2) :=
      { carrier := {w | ⟪T w, L v⟫_ℝ = ⟪L w, T v⟫_ℝ}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          change ⟪T x, L v⟫_ℝ = ⟪L x, T v⟫_ℝ at hx
          change ⟪T y, L v⟫_ℝ = ⟪L y, T v⟫_ℝ at hy
          change ⟪T (x + y), L v⟫_ℝ = ⟪L (x + y), T v⟫_ℝ
          simp only [map_add, inner_add_left, hx, hy]
        smul_mem' := by
          intro c x hx
          change ⟪T x, L v⟫_ℝ = ⟪L x, T v⟫_ℝ at hx
          change ⟪T (c • x), L v⟫_ℝ = ⟪L (c • x), T v⟫_ℝ
          simp only [map_smul, real_inner_smul_left, hx] }
    have hW : IsClosed (W : Set (LinkJetL2 P 2)) :=
      isClosed_eq (T.continuous.inner continuous_const) (L.continuous.inner continuous_const)
    have hspan : Submodule.span ℝ G ≤ W := Submodule.span_le.mpr hv
    exact (Submodule.topologicalClosure_minimal _ hspan hW) hu

  have hsymm (u v : LinkJetL2 P 2) (hu : u ∈ S) (hv : v ∈ S) :
      ⟪T u, L v⟫_ℝ = ⟪L u, T v⟫_ℝ := by
    apply hextend v _ u hu
    intro w hw
    have h := hextend w (fun z hz => hcore z w hz hw) v hv
    calc
      ⟪T w, L v⟫_ℝ = ⟪L v, T w⟫_ℝ := real_inner_comm _ _
      _ = ⟪T v, L w⟫_ℝ := h.symm
      _ = ⟪L w, T v⟫_ℝ := real_inner_comm _ _

  refine ⟨T.comp S.subtypeL, ?_, ?_⟩
  · intro u i
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      ((T u.val) (e i)) x = -(∑ a, (second u.val i a) x) - (value u.val i) x
    rw [hTchart u.val i]
    let trace := ∑ a, second u.val i a
    filter_upwards [Lp.coeFn_sub (-trace) (value u.val i), Lp.coeFn_neg trace,
      hm_coeFn_sum Finset.univ (second u.val i)] with x hsub hneg hsum
    change (-trace - value u.val i) x = _
    calc
      _ = (-trace) x - (value u.val i) x := hsub
      _ = -(∑ a, (second u.val i a) x) - (value u.val i) x := by
        change (-trace) x = -(trace x) at hneg
        change trace x = ∑ a, (second u.val i a) x at hsum
        rw [hneg, hsum]
  · intro u v
    have hLower (w : LinkJetL2 P 2) :
        L w = hmLowerJet P (Nat.zero_le 2) w :=
      restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 2) w
    change ⟪T u.val, hmLowerJet P (Nat.zero_le 2) v.val⟫_ℝ =
      ⟪hmLowerJet P (Nat.zero_le 2) u.val, T v.val⟫_ℝ
    rw [← hLower u.val, ← hLower v.val]
    exact hsymm u.val v.val u.property v.property

end

end Schauder
