import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-! On a precompact chart piece, the volume density is uniformly positive and bounded. -/

namespace Schauder

open Set
open scoped ContDiff InnerProductSpace

/-- The metric volume density is continuous on the open chart source. -/
theorem LinkAtlas.continuousOn_chartDensity
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  let x := A.param i
  have hvec (a : Fin l) : ContinuousOn (linkChartVector x a) x.source := by
    intro p hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right
        (by norm_num)
    exact (hD.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hmetric : ContinuousOn (linkChartMetric x) x.source :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hvec a).inner (hvec b)
  have hdet : Continuous (Matrix.det : Matrix (Fin l) (Fin l) ℝ → ℝ) :=
    continuous_id.matrix_det
  exact (Real.continuous_sqrt.comp hdet).comp_continuousOn hmetric

/-- The chart-volume density has a positive lower bound and a finite upper
bound on every compact subset of the chart source. -/
theorem LinkAtlas.exists_chartDensity_bounds_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsource : K ⊆ (A.param i).source) :
    ∃ (m M : ℝ), 0 < m ∧ 0 < M ∧ ∀ p ∈ K,
      m ≤ Real.sqrt (linkChartMetric (A.param i) p).det ∧
        Real.sqrt (linkChartMetric (A.param i) p).det ≤ M := by
  rcases K.eq_empty_or_nonempty with hK₀ | hKne
  · exact ⟨1, 1, one_pos, one_pos, fun p hp => (hK₀ ▸ hp).elim⟩
  let D (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  have hD : ContinuousOn D K := (A.continuousOn_chartDensity i).mono hsource
  have hDpos (p : Vec l) (hp : p ∈ K) : 0 < D p :=
    Real.sqrt_pos.mpr (A.posDef_chartMetric (hsource hp)).det_pos
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne hD
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn hKne hD
  exact ⟨D p₀, D p₁, hDpos p₀ hp₀, hDpos p₁ hp₁, fun _ hp => ⟨hmin hp, hmax hp⟩⟩

end Schauder
