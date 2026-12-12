import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations
import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison

/-! Transport of a smooth exceptional eigenbasis across regular atlases. -/

namespace Schauder

open Set
open scoped BigOperators InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The angular order-zero pairing of two smooth fields is independent of the atlas. -/
theorem LinkAtlas.inner_smoothLinkSobolev_zero_rechart (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u v : SmoothNormalSection A) :
    ⟪(smoothLinkSobolev A hsphere 0 u).val, (smoothLinkSobolev A hsphere 0 v).val⟫_ℝ =
      ⟪(smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B u)).val,
        (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B v)).val⟫_ℝ := by
  simp only [inner_smoothLinkSobolev_zero, A.riemannianVolume_eq_for_other_atlas B,
    A.rechartSmoothNormalSection_val]

/-- A smooth Jacobi eigenfield satisfies the same pointwise equation in a second atlas. -/
theorem LinkAtlas.satisfies_link_eigen_equation_rechart (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {μ : ℝ} {u : SmoothNormalSection A}
    (hu : satisfies_link_eigen_equation A μ u) :
    satisfies_link_eigen_equation B μ (A.rechartSmoothNormalSection B u) := by
  intro j q
  let θ : Γ := (B.param j) q.val
  obtain ⟨i, hi⟩ := A.covers θ
  let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
  have hp : (A.param i) p.val = (B.param j) q.val := (A.param i).right_inv hi
  change -linkJacobiAt B (A.rechartSmoothNormalSection B u) j q = _
  rw [← A.linkJacobiAt_eq_for_other_atlas B hsphere u i j p q hp]
  have heq := hu i p
  change -(linkJacobiAt A u i p) = μ • (u.val ((A.param i) p.val)).val at heq
  rw [hp] at heq
  exact heq

private theorem smoothLinkSobolev_zero_rechart_congr (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {u v : SmoothNormalSection A}
    (h : (smoothLinkSobolev A hsphere 0 u).val = (smoothLinkSobolev A hsphere 0 v).val) :
    (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B u)).val =
      (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B v)).val := by
  let a (w : SmoothNormalSection A) := (smoothLinkSobolev A hsphere 0 w).val
  let b (w : SmoothNormalSection A) :=
    (smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B w)).val
  have hnorm (w : SmoothNormalSection A) : ‖a w‖ = ‖b w‖ :=
    A.norm_smoothLinkJet_eq_for_other_atlas B hsphere w _ _ (ae_smoothLinkSobolev A hsphere w)
      (ae_smoothLinkSobolev B hsphere (A.rechartSmoothNormalSection B w))
  have hinner : ⟪a u, a v⟫_ℝ = ⟪b u, b v⟫_ℝ :=
    A.inner_smoothLinkSobolev_zero_rechart B hsphere u v
  have hsq : ‖b u - b v‖ ^ 2 = ‖a u - a v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm u, hnorm v, hinner]
  have hzero : ‖b u - b v‖ ^ 2 = 0 := by
    rw [hsq, show a u = a v from h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Transport a finite orthonormal spanning family of subthreshold eigenfields
orthogonal to translations. The transported jets span all such modes in the
new atlas. -/
theorem LinkAtlas.exceptional_smooth_basis_rechart (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) {m : ℕ}
    (U : Fin m → SmoothNormalSection A) (μ : Fin m → ℝ)
    (hb : Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val))
    (hμ : ∀ i, μ i < (k : ℝ) - 1)
    (hEig : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (horth : ∀ i w, w ∈ linkTranslationJets A →
      ⟪(smoothLinkSobolev A hsphere 0 (U i)).val, w⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) =
      Submodule.span ℝ {v | ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets A ν ∧
        ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0}) :
    let U' := fun i => A.rechartSmoothNormalSection B (U i)
    let b' := fun i => (smoothLinkSobolev B hsphere 0 (U' i)).val
    Orthonormal ℝ b' ∧
      (∀ i, satisfies_link_eigen_equation B (μ i) (U' i)) ∧
      (∀ i w, w ∈ linkTranslationJets B → ⟪b' i, w⟫_ℝ = 0) ∧
      Submodule.span ℝ (range b') =
        Submodule.span ℝ {v | ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets B ν ∧
          ∀ w ∈ linkTranslationJets B, ⟪v, w⟫_ℝ = 0} := by
  intro U' b'
  have hb' : Orthonormal ℝ b' := by
    constructor
    · intro i
      refine (A.norm_smoothLinkJet_eq_for_other_atlas B hsphere (U i) _ _
        (ae_smoothLinkSobolev A hsphere (U i)) (ae_smoothLinkSobolev B hsphere (U' i))).symm.trans ?_
      exact hb.norm_eq_one i
    · intro i j hij
      exact (A.inner_smoothLinkSobolev_zero_rechart B hsphere (U i) (U j)).symm.trans
        (hb.inner_eq_zero hij)
  have hEig' (i : Fin m) : satisfies_link_eigen_equation B (μ i) (U' i) :=
    A.satisfies_link_eigen_equation_rechart B hsphere (hEig i)
  have horth' (i : Fin m) (w : LinkJetL2 B 0) (hw : w ∈ linkTranslationJets B) :
      ⟪b' i, w⟫_ℝ = 0 :=
    (A.linkTranslationJets_orthogonal_iff_for_other_atlas B hsphere (U i)).mp (horth i) w hw
  refine ⟨hb', hEig', horth', le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨μ i, hμ i, ⟨U' i, hEig' i, ae_smoothLinkSobolev B hsphere (U' i)⟩, horth' i⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨ν, hν, ⟨uB, huB, hrepB⟩, hvorth⟩
    let uA := B.rechartSmoothNormalSection A uB
    let vA := (smoothLinkSobolev A hsphere 0 uA).val
    have hvB : (smoothLinkSobolev B hsphere 0 uB).val = v :=
      smoothLinkSobolev_eq_of_ae B hsphere uB hrepB
    have hvA : vA ∈ Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) := by
      rw [hspan]
      apply Submodule.subset_span
      refine ⟨ν, hν, ⟨uA, B.satisfies_link_eigen_equation_rechart A hsphere huB,
        ae_smoothLinkSobolev A hsphere uA⟩, ?_⟩
      apply (B.linkTranslationJets_orthogonal_iff_for_other_atlas A hsphere uB).mp
      rw [hvB]
      exact hvorth
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvA
    let sA := finsetSmoothNormalSection A Finset.univ c U
    let sB := finsetSmoothNormalSection B Finset.univ c U'
    have hsumA : (smoothLinkSobolev A hsphere 0 sA).val = vA := by
      change (smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A Finset.univ c U)).val = vA
      rw [smoothLinkSobolev_finsetSmoothNormalSection]
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc
    have hsAB : A.rechartSmoothNormalSection B sA = sB := Subtype.ext rfl
    have huAB : A.rechartSmoothNormalSection B uA = uB := Subtype.ext rfl
    have hsumB := smoothLinkSobolev_zero_rechart_congr A B hsphere
      (u := sA) (v := uA) hsumA
    rw [hsAB, huAB, hvB] at hsumB
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, ?_⟩
    change ∑ i, c i • (smoothLinkSobolev B hsphere 0 (U' i)).val = v
    rw [show v = (smoothLinkSobolev B hsphere 0
      (finsetSmoothNormalSection B Finset.univ c U')).val from hsumB.symm,
      smoothLinkSobolev_finsetSmoothNormalSection]
    simp only [Submodule.coe_sum, Submodule.coe_smul]

end Schauder
