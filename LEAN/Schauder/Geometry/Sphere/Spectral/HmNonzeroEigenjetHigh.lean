import Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry
import Schauder.Geometry.Sphere.LowModes.HmTranslationSecondOrderRealization
import Schauder.Geometry.Sphere.LowModes.HmRotationSecondOrderRealization
import Schauder.Geometry.Sphere.LowModes.HmLowModeRepresentedJetKernel
import Schauder.Geometry.Sphere.Sobolev.HmTangentJetCellSupport

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- A value jet is determined by its almost-everywhere representative on each chart. -/
private theorem hmEigen_value_ext (P : LinkAtlas 2 hmSphere)
    {v w : LinkJetL2 P 0}
    (h : ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v ⟨0, i, Fin.elim0⟩) x = (w ⟨0, i, Fin.elim0⟩) x) :
    v = w := by
  have hcomponent : ∀ t : LinkJetIndex P 0, v t = w t := by
    rintro ⟨j, i, a⟩
    have hj : j = (0 : Fin (0 + 1)) := by
      apply Fin.ext
      have hjlt := j.isLt
      omega
    subst j
    have ha : a = (Fin.elim0 : Fin 0 → Fin 3) :=
      funext fun k => Fin.elim0 k
    subst a
    exact Lp.ext (h i)
  exact congrArg (WithLp.toLp 2) (funext hcomponent)

set_option maxHeartbeats 1000000 in

/-- A nonzero shifted-trace eigenvalue forces the value jet to be orthogonal to both low-mode families. -/
theorem hm_mem_highSobolevSubspace_of_nonzero_eigenjet
    (P : LinkAtlas 2 hmSphere) (u : ↥(hmTangentSobolevSubspace P 2))
    {eigenvalue : ℝ} (heigenvalue : eigenvalue ≠ 0)
    (htrace : ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      x ∈ P.integrationCell i →
        let u₀ := (hmJetComponent P u.val 0 (Nat.zero_le 2) i Fin.elim0) x
        let lap := ∑ a : Fin 3,
          (hmJetComponent P u.val 2 (Nat.le_refl 2) i (fun _ => a)) x;
        -lap - u₀ = eigenvalue • u₀) :
    u.val ∈ hmHighSobolevSubspace P 2 := by
  obtain ⟨T, hT, hsym⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let lower := hmLowerJet P (Nat.zero_le 2)
  let idx (i : Fin P.count) : LinkJetIndex P 0 := ⟨0, i, Fin.elim0⟩
  have hlower (v : LinkJetL2 P 2) (i : Fin P.count) :
      lower v (idx i) = hmJetComponent P v 0 (Nat.zero_le 2) i Fin.elim0 :=
    (congrArg (fun z : LinkJetL2 P 0 => z (idx i))
      (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 2) v)).symm

  have heig : T u = eigenvalue • lower u.val := by
    apply hmEigen_value_ext P
    intro i
    let value := hmJetComponent P u.val 0 (Nat.zero_le 2) i Fin.elim0
    let diag (a : Fin 3) := hmJetComponent P u.val 2 (Nat.le_refl 2) i (fun _ => a)
    have hoff₀ : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        x ∉ P.integrationCell i → value x = 0 :=
      ae_eq_zero_off_integrationCell_hmTangentSobolev P u.property
        ⟨⟨0, by decide⟩, i, Fin.elim0⟩
    have hoff₂ : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        ∀ a : Fin 3, x ∉ P.integrationCell i → (diag a) x = 0 :=
      ae_all_iff.mpr fun a =>
        ae_eq_zero_off_integrationCell_hmTangentSobolev P u.property
          ⟨⟨2, by decide⟩, i, fun _ => a⟩
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (T u (idx i)) x = ((eigenvalue • lower u.val) (idx i)) x
    have hscale : (eigenvalue • lower u.val) (idx i) = eigenvalue • value := by
      change eigenvalue • (lower u.val (idx i)) = eigenvalue • value
      rw [hlower]
    rw [hscale]
    filter_upwards [hT u i, htrace i, hoff₀, hoff₂, Lp.coeFn_smul eigenvalue value]
      with x hTx he hx₀ hx₂ hs
    change (T u (idx i)) x = (eigenvalue • value) x
    change (T u (idx i)) x = -(∑ a : Fin 3, (diag a) x) - value x at hTx
    change (eigenvalue • value) x = eigenvalue • value x at hs
    rw [hTx, hs]
    by_cases hx : x ∈ P.integrationCell i
    · exact he hx
    · have hz (a : Fin 3) : (diag a) x = 0 := hx₂ a hx
      simp only [hz, hx₀ hx, Finset.sum_const_zero, neg_zero, sub_zero, smul_zero]

  have hpair_of_low_rep (w : LinkJetL2 P 0) (U : hmSphere → Vec 3)
      (hmode : (∃ c : Vec 3, U = fun θ => hmTangentProjection θ c) ∨
        (∃ c : Vec 3, U = hmRotationMode c))
      (hw : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (w t) x = hmWeightedJet P U t x) :
      ⟪lower u.val, w⟫_ℝ = 0 := by
    have hlift : ∃ v : ↥(hmTangentSobolevSubspace P 2),
        ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
          (v.val t) x = hmWeightedJet P U t x := by
      rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨v, hv, hrep⟩ := P.exists_hmTranslation_tangentSobolev_two c
        exact ⟨⟨v, hv⟩, hrep⟩
      · exact P.exists_hmRotation_tangentSobolev_two c
    obtain ⟨v, hrep⟩ := hlift
    have hvalue : lower v.val = w := by
      apply hmEigen_value_ext P
      intro i
      change ∀ᵐ x ∂(volume : Measure (Vec 2)), (lower v.val (idx i)) x = (w (idx i)) x
      rw [hlower]
      filter_upwards [hrep ⟨⟨0, by decide⟩, i, Fin.elim0⟩, hw (idx i)] with x h₂ h₀
      exact h₂.trans h₀.symm
    have hkernel := ae_hm_shifted_trace_eq_zero_of_represented_low_mode P U v.val hmode hrep
    have hTv : T v = 0 := by
      apply hmEigen_value_ext P
      intro i
      change ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (T v (idx i)) x = (0 : Lp (Vec 3) 2 (volume : Measure (Vec 2))) x
      filter_upwards [hT v i, hkernel i,
        Lp.coeFn_zero (E := Vec 3) (p := 2) (μ := (volume : Measure (Vec 2)))]
        with x ht hk hz
      exact (ht.trans hk).trans hz.symm
    have hscaled : eigenvalue * ⟪lower u.val, w⟫_ℝ = 0 := by
      calc
        _ = ⟪T u, lower v.val⟫_ℝ := by
          rw [heig, hvalue, real_inner_smul_left]
        _ = ⟪lower u.val, T v⟫_ℝ := hsym u v
        _ = 0 := by rw [hTv, inner_zero_right]
    exact (mul_eq_zero.mp hscaled).resolve_left heigenvalue

  let W : Submodule ℝ (LinkJetL2 P 0) :=
    { carrier := {w | ⟪lower u.val, w⟫_ℝ = 0}
      zero_mem' := inner_zero_right _
      add_mem' := by
        intro v w hv hw
        change ⟪lower u.val, v⟫_ℝ = 0 at hv
        change ⟪lower u.val, w⟫_ℝ = 0 at hw
        change ⟪lower u.val, v + w⟫_ℝ = 0
        rw [inner_add_right, hv, hw, add_zero]
      smul_mem' := by
        intro c w hw
        change ⟪lower u.val, w⟫_ℝ = 0 at hw
        change ⟪lower u.val, c • w⟫_ℝ = 0
        rw [real_inner_smul_right, hw, mul_zero] }

  refine ⟨u.property, ?_⟩
  first
  | apply Submodule.mem_orthogonal.mpr
  | skip
  intro w hw
  have hwW : w ∈ W := by
    refine (Submodule.span_le.mpr ?_) hw
    intro z hz
    change ⟪lower u.val, z⟫_ℝ = 0
    unfold hmLowJets at hz
    first
    | obtain ⟨U, hmode, hrep⟩ := hz
      exact hpair_of_low_rep z U hmode hrep
    | obtain ⟨U, hrep, hmode⟩ := hz
      exact hpair_of_low_rep z U hmode hrep
    | rcases hz with ⟨c, hrep⟩ | ⟨c, hrep⟩
      · exact hpair_of_low_rep z (fun θ => hmTangentProjection θ c)
          (Or.inl ⟨c, rfl⟩) hrep
      · exact hpair_of_low_rep z (hmRotationMode c) (Or.inr ⟨c, rfl⟩) hrep
    | obtain ⟨c, ht | hr⟩ := hz
      · exact hpair_of_low_rep z (fun θ => hmTangentProjection θ c)
          (Or.inl ⟨c, rfl⟩) ht
      · exact hpair_of_low_rep z (hmRotationMode c) (Or.inr ⟨c, rfl⟩) hr
  change ⟪lower u.val, w⟫_ℝ = 0 at hwW
  first
  | exact hwW
  | exact (real_inner_comm _ _).trans hwW

end Schauder
