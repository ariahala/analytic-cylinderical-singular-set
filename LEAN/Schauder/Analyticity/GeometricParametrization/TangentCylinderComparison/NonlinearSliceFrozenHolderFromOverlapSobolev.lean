import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenHolderFromOverlap

/-! # Frozen angular Sobolev estimates from overlap -/

namespace Schauder.Analyticity

open Metric Set
open scoped ENNReal BigOperators

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem exists_smoothLinkSobolev_residual_at
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {s : ℕ} {q : Point n → C(Γ, Vec d)}
    {χ : C(Γ, Vec d)} {c p : Point n} {K : ℝ} (hK : 0 ≤ K)
    (hq : PhysicalAnnularAngularSobolevBound A hsphere s q χ c.2 c.1 K)
    (hp : p ∈ physicalAnnularBaseBall c) :
    ∃ u : SmoothNormalSection A,
      (∀ θ, (u.val θ).val = q p θ - χ θ) ∧ ‖smoothLinkSobolev A hsphere (s+2) u‖ ≤ K := by
  obtain ⟨T, hT, hb⟩ := hq 0 (Nat.zero_le 2)
  let w : Fin 0 → Point n := fun _ => 0
  obtain ⟨u, hu, hTu⟩ := hT p hp w
  have hsup : ENNReal.ofReal ‖T p‖ ≤ ⨆ a ∈ physicalAnnularBaseBall c, ENNReal.ofReal ‖T a‖ :=
    le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  have hloc : ENNReal.ofReal ‖T p‖ ≤ physicalAnnularHolderNorm c.2 c.1 0 T :=
    hsup.trans (le_add_of_nonneg_right bot_le)
  have hTp : ‖T p‖ ≤ K := (ENNReal.ofReal_le_ofReal_iff hK).mp
    (hloc.trans (hb 0 le_rfl (by norm_num)).1)
  refine ⟨u, fun θ => by simpa only [weightedAngularHeightJet_zero] using hu θ, ?_⟩
  change ‖smoothLinkSobolev A hsphere (s + 2 - 0) u‖ ≤ K
  rw [← hTu]
  exact (by simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    (T p).le_opNorm w : ‖T p w‖ ≤ ‖T p‖).trans hTp

/-- Two local angular estimates compare the frozen profiles in the same Sobolev
space once the actual divided heights agree at one physical point. -/
theorem frozenSobolevHeight_le_of_common_physicalHeight
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {s : ℕ} {q q' : Point n → C(Γ, Vec d)}
    {χ χ' : SmoothNormalSection A} {φ φ' : C(Γ, Vec d)}
    {c c' p : Point n} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hχ : ∀ θ, (χ.val θ).val = φ θ) (hχ' : ∀ θ, (χ'.val θ).val = φ' θ)
    (hq : PhysicalAnnularAngularSobolevBound A hsphere s q φ c.2 c.1 K)
    (hq' : PhysicalAnnularAngularSobolevBound A hsphere s q' φ' c'.2 c'.1 K')
    (hp : p ∈ physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c')
    (he : q p = q' p) :
    ‖smoothLinkSobolev A hsphere (s+2) χ - smoothLinkSobolev A hsphere (s+2) χ'‖ ≤ K + K' := by
  obtain ⟨u, hu, huK⟩ := exists_smoothLinkSobolev_residual_at hK hq hp.1
  obtain ⟨u', hu', huK'⟩ := exists_smoothLinkSobolev_residual_at hK' hq' hp.2
  let Q : SmoothNormalSection A :=
    ⟨χ.val + u.val, fun i j => (χ.property i j).add (u.property i j)⟩
  have hQ : ∀ θ : Γ, Q.val θ = (1 : ℝ) • χ.val θ + (1 : ℝ) • u.val θ := by
    intro θ
    simp only [one_smul]
    rfl
  have hQ' : ∀ θ : Γ, Q.val θ = (1 : ℝ) • χ'.val θ + (1 : ℝ) • u'.val θ := by
    intro θ
    apply Subtype.ext
    change (χ.val θ).val + (u.val θ).val =
      ((1 : ℝ) • χ'.val θ + (1 : ℝ) • u'.val θ).val
    simp only [one_smul]
    change (χ.val θ).val + (u.val θ).val = (χ'.val θ).val + (u'.val θ).val
    rw [hχ, hχ', hu, hu', he]
    abel
  have hlin := smoothLinkSobolev_linear_combination A hsphere (s+2) χ u Q 1 1 hQ
  have hlin' := smoothLinkSobolev_linear_combination A hsphere (s+2) χ' u' Q 1 1 hQ'
  simp only [one_smul] at hlin hlin'
  let H := smoothLinkSobolev A hsphere (s+2)
  have hdiff : H χ - H χ' = H u' - H u := by
    have hadd : H χ + H u = H χ' + H u' := hlin.symm.trans hlin'
    calc
      _ = ((H χ + H u) - (H χ' + H u')) + (H u' - H u) := by abel
      _ = _ := by rw [hadd, sub_self, zero_add]
  rw [hdiff]
  exact (norm_sub_le _ _).trans (by simpa only [add_comm] using add_le_add huK' huK)

end Schauder.Analyticity
