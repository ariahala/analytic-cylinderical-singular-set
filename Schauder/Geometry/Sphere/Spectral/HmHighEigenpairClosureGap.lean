import Schauder.Geometry.Sphere.Spectral.HmAngularGraphEigenvalueOrthogonality
import Schauder.Geometry.Sphere.Spectral.HmFiniteHighGraphGap

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The gap inequality passes from high angular eigenpairs to their closed linear span. -/
theorem hm_high_eigenpair_closure_gap (P : LinkAtlas 2 hmSphere)
    (z : HmSobolev P 0 × HmSobolev P 0)
    (hz : z ∈ closure ((Submodule.span ℝ
      {w : HmSobolev P 0 × HmSobolev P 0 |
        ∃ (U : HmSobolev P 2) (eigenvalue : ℝ),
          4 ≤ eigenvalue ∧
          hmLowerJet P (show 0 ≤ 2 by decide) U.val = w.1.val ∧
          has_hm_angular_image P (s := 0) U (eigenvalue • w.1) ∧
          w.2 = eigenvalue • w.1}) : Set (HmSobolev P 0 × HmSobolev P 0))) :
    4 * ‖z.1‖ ^ 2 ≤ ⟪z.1, z.2⟫_ℝ := by
  classical
  let E := HmSobolev P 0
  let S : Set (E × E) := {w |
    ∃ (U : HmSobolev P 2) (eigenvalue : ℝ),
      4 ≤ eigenvalue ∧
      hmLowerJet P (show 0 ≤ 2 by decide) U.val = w.1.val ∧
      has_hm_angular_image P (s := 0) U (eigenvalue • w.1) ∧
      w.2 = eigenvalue • w.1}
  change z ∈ closure (↑(Submodule.span ℝ S) : Set (E × E)) at hz
  let K : Set (E × E) := {w | 4 * ‖w.1‖ ^ 2 ≤ ⟪w.1.val, w.2.val⟫_ℝ}
  have hclosed : IsClosed K := by
    have hleft : Continuous (fun w : E × E => 4 * ‖w.1‖ ^ 2) :=
      continuous_const.mul (continuous_fst.norm.pow 2)
    have hfst : Continuous (fun w : E × E => w.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hsnd : Continuous (fun w : E × E => w.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact isClosed_le hleft (hfst.inner hsnd)
  have hspan : (↑(Submodule.span ℝ S) : Set (E × E)) ⊆ K := by
    intro w hw
    let finite (v : E × E) : Prop :=
      ∃ (ι : Type) (hι : Fintype ι),
        letI := hι
        ∃ (g : ι → E × E) (c : ι → ℝ),
          (∀ i, g i ∈ S) ∧ v = ∑ i, c i • g i
    have hfinite : finite w := by
      refine Submodule.span_induction (p := fun v _ => finite v) ?_ ?_ ?_ ?_ hw
      · intro v hv
        exact ⟨Unit, inferInstance, fun _ => v, fun _ => 1, fun _ => hv, by simp⟩
      · exact ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), by simp⟩
      · intro x y _ _ hx hy
        obtain ⟨ι, hι, g, c, hg, hxsum⟩ := hx
        obtain ⟨κ, hκ, k, d, hk, hysum⟩ := hy
        letI := hι
        letI := hκ
        refine ⟨ι ⊕ κ, inferInstance, Sum.elim g k, Sum.elim c d, ?_, ?_⟩
        · intro i
          cases i with
          | inl i => exact hg i
          | inr i => exact hk i
        · rw [Fintype.sum_sum_type, hxsum, hysum]
          rfl
      · intro b x _ hx
        obtain ⟨ι, hι, g, c, hg, hxsum⟩ := hx
        letI := hι
        refine ⟨ι, hι, g, fun i => b * c i, hg, ?_⟩
        rw [hxsum, Finset.smul_sum]
        simp only [mul_smul]
    obtain ⟨ι, hι, g, c, hg, hwSum⟩ := hfinite
    letI := hι
    have hgen (i : ι) : ∃ (U : HmSobolev P 2) (eigenvalue : ℝ),
        4 ≤ eigenvalue ∧
        hmLowerJet P (show 0 ≤ 2 by decide) U.val = (g i).1.val ∧
        has_hm_angular_image P (s := 0) U (eigenvalue • (g i).1) ∧
        (g i).2 = eigenvalue • (g i).1 := hg i
    choose U eigenvalue hspec using hgen
    -- Repeated eigenvalues need not have orthogonal generators; sum each fiber first.
    let a (i : ι) : LinkJetL2 P 0 := c i • (g i).1.val
    let D : Finset ℝ := Finset.univ.image eigenvalue
    have hgap (t : ℝ) (ht : t ∈ D) : 4 ≤ t := by
      change t ∈ Finset.univ.image eigenvalue at ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hspec i).1
    let A (t : ℝ) : LinkJetL2 P 0 := ∑ i : ι, if eigenvalue i = t then a i else 0
    have hgroup (f : ℝ → ℝ) :
        (∑ t ∈ D, f t • A t) = ∑ i : ι, f (eigenvalue i) • a i := by
      simp only [A, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (eigenvalue i)]
      · rw [if_pos rfl]
      · intro t _ hne
        rw [if_neg (Ne.symm hne), smul_zero]
      · intro h
        exact (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).elim
    let fst : E × E →ₗ[ℝ] LinkJetL2 P 0 :=
      (hmHighSobolevSubspace P 0).subtype.comp (LinearMap.fst ℝ E E)
    let snd : E × E →ₗ[ℝ] LinkJetL2 P 0 :=
      (hmHighSobolevSubspace P 0).subtype.comp (LinearMap.snd ℝ E E)
    have hfst : w.1.val = ∑ t ∈ D, A t := by
      have h := congrArg fst hwSum
      simp only [map_sum, map_smul] at h
      change w.1.val = ∑ i : ι, a i at h
      have hsum := hgroup (fun _ => 1)
      simp only [one_smul] at hsum
      exact h.trans hsum.symm
    have hsnd : w.2.val = ∑ t ∈ D, t • A t := by
      calc
        w.2.val = ∑ i : ι, c i • (g i).2.val := by
          have h := congrArg snd hwSum
          simp only [map_sum, map_smul] at h
          exact h
        _ = ∑ i : ι, eigenvalue i • a i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hspec i).2.2.2]
          change c i • (eigenvalue i • (g i).1.val) =
            eigenvalue i • (c i • (g i).1.val)
          rw [← mul_smul, ← mul_smul, mul_comm (c i) (eigenvalue i)]
        _ = _ := (hgroup id).symm
    have horth (t r : ℝ) (htr : t ≠ r) : ⟪A t, A r⟫_ℝ = 0 := by
      dsimp only [A]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : eigenvalue i = t
      · by_cases hj : eigenvalue j = r
        · rw [if_pos hi, if_pos hj]
          have hne : eigenvalue i ≠ eigenvalue j := by rwa [hi, hj]
          have hij := inner_hm_value_eq_zero_of_distinct_graph_eigenvalues P
            (u := U i) (w := U j) (v := (g i).1) (z := (g j).1) hne
            (hspec i).2.1 (hspec j).2.1 (hspec i).2.2.1 (hspec j).2.2.1
          simp only [a, real_inner_smul_left, real_inner_smul_right, hij, mul_zero]
        · rw [if_neg hj, inner_zero_right]
      · rw [if_neg hi, inner_zero_left]
    have hpair (f : ℝ → ℝ) :
        ⟪∑ t ∈ D, A t, ∑ r ∈ D, f r • A r⟫_ℝ =
          ∑ t ∈ D, f t * ‖A t‖ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [inner_sum, Finset.sum_eq_single t]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      · intro r _ hrt
        rw [real_inner_smul_right, horth t r (Ne.symm hrt), mul_zero]
      · intro h
        exact (h ht).elim
    have hnorm : ‖w.1‖ ^ 2 = ∑ t ∈ D, ‖A t‖ ^ 2 := by
      change ‖w.1.val‖ ^ 2 = _
      calc
        ‖w.1.val‖ ^ 2 = ⟪w.1.val, w.1.val⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ∑ t ∈ D, ‖A t‖ ^ 2 := by
          rw [hfst]
          simpa only [one_smul, one_mul] using hpair (fun _ => 1)
    have henergy : ⟪w.1.val, w.2.val⟫_ℝ = ∑ t ∈ D, t * ‖A t‖ ^ 2 := by
      rw [hfst, hsnd]
      exact hpair id
    change 4 * ‖w.1‖ ^ 2 ≤ ⟪w.1.val, w.2.val⟫_ℝ
    rw [hnorm, henergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (hgap t ht) (sq_nonneg ‖A t‖)
  change z ∈ K
  exact closure_minimal hspan hclosed hz

end

end Schauder
