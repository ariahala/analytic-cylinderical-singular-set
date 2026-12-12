import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartPairing

/-! # The angular L² norm controls the actual values in a precompact chart -/

namespace Schauder.Analyticity

open MeasureTheory Set

/-- The order-zero angular Sobolev norm controls the unweighted L² norm of a
smooth normal section in a fixed precompact chart region. The chart constant
is chosen before the section. -/
theorem exists_norm_toLp_linkChartValue_le {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {Ω : Set (Vec l)} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hsource : closure Ω ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : SmoothNormalSection A,
      ∃ hU : MemLp (fun p => (U.val (A.param i p)).val) 2 ((volume : Measure (Vec l)).restrict Ω),
        ‖hU.toLp (fun p => (U.val (A.param i p)).val)‖ ≤ B * ‖smoothLinkSobolev A hsphere 0 U‖ := by
  obtain ⟨P, hP, _⟩ := A.exists_linkSobolev_zero_chartPairing hsphere i Ω hΩ hK hsource
  refine ⟨‖P‖, P.opNorm_nonneg, fun U => ?_⟩
  let u := smoothLinkSobolev A hsphere 0 U
  let f (p : Vec l) := (U.val (A.param i p)).val
  have hae : P u =ᵐ[(volume : Measure (Vec l)).restrict Ω] f := hP U
  have hf : MemLp f 2 ((volume : Measure (Vec l)).restrict Ω) :=
    MemLp.ae_eq hae (Lp.memLp (P u))
  have heq : hf.toLp f = P u := Lp.ext (hf.coeFn_toLp.trans hae.symm)
  refine ⟨hf, ?_⟩
  change ‖hf.toLp f‖ ≤ ‖P‖ * ‖u‖
  rw [heq]
  exact P.le_opNorm u

end Schauder.Analyticity
