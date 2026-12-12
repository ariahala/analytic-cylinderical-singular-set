import TauCeti.Analysis.Pseudodifferential.DistributionalRegularity

/-! Local elliptic regularity for finite systems with a common scalar principal part. -/

noncomputable section

open Distribution LineDeriv TauCeti TopologicalSpace
open scoped ContDiff Distributions LineDeriv

namespace Schauder

/-- A second-order scalar elliptic principal part shared by all components
raises the regularity of a system with first-order coupling, one order at a time. -/
theorem isLocallySobolevAt_of_coupled_elliptic_system
    {n : ℕ} {Ω : Opens (CoordinateSpace n)} {I ι κ : Type*}
    (T : I → 𝓓'(Ω, ℂ)) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (h0 : ∀ i, (T i).IsLocallySobolevAt 0 x)
    (t : Finset ι) (c : ι → ℂ) {g : ι → CoordinateSpace n → ℝ}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) {k : ι → ℕ}
    (m : ∀ a, Fin (k a) → CoordinateSpace n) (hk : ∀ a ∈ t, k a ≤ 2)
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun a ↦ c a * g a x) m 2 ξ ≠ 0)
    (u : Finset κ) (component : κ → I) {b : I → κ → CoordinateSpace n → ℝ}
    (hb : ∀ i a, ContDiff ℝ ∞ (b i a)) {j : κ → ℕ}
    (dr : ∀ a, Fin (j a) → CoordinateSpace n) (hj : ∀ a ∈ u, j a ≤ 1)
    (hEq : ∀ i, (∑ a ∈ t, c a • smulLeftCLM (hg a) (∂^{m a} (T i))) =
      ∑ a ∈ u, smulLeftCLM (hb i a) (∂^{dr a} (T (component a))))
    (i : I) (s : ℝ) : (T i).IsLocallySobolevAt s x := by
  classical
  have hNat (N : ℕ) : ∀ i, (T i).IsLocallySobolevAt (N : ℝ) x := by
    induction N with
    | zero => simpa using h0
    | succ N ih =>
      intro i
      have hRight :
          (∑ a ∈ u, smulLeftCLM (hb i a) (∂^{dr a} (T (component a)))).IsLocallySobolevAt
              ((N : ℝ) - 1) x := by
        refine Finset.sum_induction _ (fun S : 𝓓'(Ω, ℂ) ↦
            S.IsLocallySobolevAt ((N : ℝ) - 1) x)
          (fun _ _ ↦ IsLocallySobolevAt.add) (isLocallySobolevAt_zero_iff.mpr hx) ?_
        intro a ha
        refine (((ih (component a)).iteratedLineDerivOp (dr a)).mono ?_).smulLeftCLM
          (hb i a)
        have hja : (j a : ℝ) ≤ 1 := by exact_mod_cast hj a ha
        exact sub_le_sub_left hja _
      have hLeft := hRight
      rw [← hEq i] at hLeft
      have hNext := Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
        hg hk hσ hLeft
      have hindex : (N : ℝ) - 1 + (2 : ℕ) = (N.succ : ℝ) := by
        push_cast
        ring
      rwa [hindex] at hNext
  obtain ⟨N, hN⟩ := exists_nat_ge s
  exact (hNat N i).mono hN

end Schauder
