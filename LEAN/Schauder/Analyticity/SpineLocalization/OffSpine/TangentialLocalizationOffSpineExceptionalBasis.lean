import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedHighEstimate

/-! Uniform exceptional-basis and projection bounds for off-spine estimates. -/

namespace Schauder.Analyticity

open Set Metric
open scoped BigOperators NNReal InnerProductSpace

open private minimalFixed_norm_eq_one
  from Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedHighEstimate

noncomputable section

/-- Select the exceptional eigenvalues on one atlas. Rechart the smooth modes
to obtain uniform coefficient and Sobolev synthesis bounds at all three jet
orders, together with operator bounds for the complementary projections. -/
theorem exists_uniform_offSpine_exceptional_basis
    (l m s : ℕ) (hl : 1 ≤ l) (Γ : Set (Vec (l + 1 + m))) :
    let k := l + 1
    ∃ (j : ℕ) (μ : Fin j → ℝ) (cMax B D : ℝ≥0),
      (∀ i, μ i < (k : ℝ) - 1) ∧ (∀ i, ‖(k : ℝ) - 1 - μ i‖₊ ≤ cMax) ∧
      ∀ (A : LinkAtlas l Γ) (hA : is_minimal_cone_link A),
        let hsphere := minimalFixed_norm_eq_one A hA
        ∃ U : Fin j → SmoothNormalSection A,
          (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) ∧
          Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) ∧
          (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
            Set (LinkJetL2 A 0)) = exceptionalLinkRange A k ∧
          (∀ t, t = s ∨ t = s + 1 ∨ t = s + 2 →
            (∑ i, ‖smoothLinkSobolev A hsphere t (U i)‖₊) ≤ B) ∧
          ‖finiteLinkModeProjection A hsphere U s‖ ≤ (D : ℝ) ∧
          ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) -
            finiteLinkModeProjection A hsphere U s‖ ≤ (D : ℝ) := by
  classical
  intro k
  have hk : 2 ≤ k := by dsimp [k]; omega
  by_cases hmodel : ∃ A : LinkAtlas l Γ, is_minimal_cone_link A
  · obtain ⟨A₀, hA₀⟩ := hmodel
    have hsphere := minimalFixed_norm_eq_one A₀ hA₀
    obtain ⟨j, b, μ, hb, hbEig, hspan⟩ :=
      exists_orthonormal_span_subthreshold_eigenjets_orthogonal_translations A₀ hsphere k
    obtain ⟨U₀, hU₀, hrep⟩ :=
      exists_smooth_eigenmode_representatives A₀ hsphere b μ (fun i => (hbEig i).2.1)
    have hμ (i : Fin j) : μ i < (k : ℝ) - 1 := (hbEig i).1
    have hbEq : (fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) = b := funext hrep
    have hbU₀ : Orthonormal ℝ (fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) := by
      rwa [hbEq]
    have hbOrth (i : Fin j) (w : LinkJetL2 A₀ 0) (hw : w ∈ linkTranslationJets A₀) :
        ⟪(smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val, w⟫_ℝ = 0 := by
      rw [hrep]
      exact (hbEig i).2.2 w hw
    have hbSpan : Submodule.span ℝ (range fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) =
        Submodule.span ℝ {v | ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets A₀ ν ∧
          ∀ w ∈ linkTranslationJets A₀, ⟪v, w⟫_ℝ = 0} := by
      rwa [hbEq]
    let cMax : ℝ≥0 := ∑ i, ‖(k : ℝ) - 1 - μ i‖₊
    let B₀ (t : ℕ) : ℝ≥0 := ∑ i, ‖smoothLinkSobolev A₀ hsphere t (U₀ i)‖₊
    let B := B₀ s + B₀ (s + 1) + B₀ (s + 2)
    let D : ℝ≥0 := 1 + B
    refine ⟨j, μ, cMax, B, D, hμ, ?_, ?_⟩
    · intro i
      exact Finset.single_le_sum (f := fun i => ‖(k : ℝ) - 1 - μ i‖₊)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    intro A hA
    let U (i : Fin j) := A₀.rechartSmoothNormalSection A (U₀ i)
    obtain ⟨hbU, hU, _, hSpan⟩ :=
      A₀.exceptional_smooth_basis_rechart A hsphere k U₀ μ hbU₀ hμ hU₀ hbOrth hbSpan
    have hRange : (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
        Set (LinkJetL2 A 0)) = exceptionalLinkRange A k :=
      (congrArg (fun S : Submodule ℝ (LinkJetL2 A 0) => (S : Set (LinkJetL2 A 0))) hSpan).trans
        (exceptionalLinkRange_eq_span_subthreshold_orthogonal_translations A k hk hA.1).symm
    have hNorm (t : ℕ) (i : Fin j) :
        ‖smoothLinkSobolev A hsphere t (U i)‖ = ‖smoothLinkSobolev A₀ hsphere t (U₀ i)‖ :=
      (A₀.norm_smoothLinkJet_eq_for_other_atlas A hsphere (U₀ i) _ _
        (ae_smoothLinkSobolev A₀ hsphere (U₀ i)) (ae_smoothLinkSobolev A hsphere (U i))).symm
    have hBound (t : ℕ) (ht : t = s ∨ t = s + 1 ∨ t = s + 2) :
        (∑ i, ‖smoothLinkSobolev A hsphere t (U i)‖₊) ≤ B := by
      have hsum : (∑ i, ‖smoothLinkSobolev A hsphere t (U i)‖₊) = B₀ t := by
        apply Finset.sum_congr rfl
        intro i _
        exact NNReal.eq (hNorm t i)
      rw [hsum]
      rcases ht with rfl | rfl | rfl
      · exact le_self_add.trans le_self_add
      · exact le_add_self.trans le_self_add
      · exact le_add_self
    let P := finiteLinkModeProjection A hsphere U s
    have hP : ‖P‖ ≤ (B : ℝ) := by
      apply (norm_finiteLinkModeProjection_le A hsphere U s hbU).trans
      simpa only [NNReal.coe_sum, coe_nnNorm] using
        (NNReal.coe_le_coe.mpr (hBound s (Or.inl rfl)))
    refine ⟨U, hU, hbU, hRange, hBound, ?_, ?_⟩
    · exact hP.trans (by change (B : ℝ) ≤ 1 + B; linarith only [])
    · change ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) - P‖ ≤ 1 + (B : ℝ)
      have hId : ‖ContinuousLinearMap.id ℝ (LinkSobolev A s)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      exact (norm_sub_le (ContinuousLinearMap.id ℝ (LinkSobolev A s)) P).trans (add_le_add hId hP)
  · refine ⟨0, Fin.elim0, 0, 0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact fun A hA => (hmodel ⟨A, hA⟩).elim

end

end Schauder.Analyticity
