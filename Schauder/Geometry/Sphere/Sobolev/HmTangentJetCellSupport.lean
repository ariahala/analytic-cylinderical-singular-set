import Schauder.HarmonicMapFixedEstimate
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport

namespace Schauder

open MeasureTheory

/-- Completion preserves the zero extension of every harmonic tangent jet component. -/
theorem ae_eq_zero_off_integrationCell_hmTangentSobolev
    (P : LinkAtlas 2 hmSphere) {s : ℕ} {u : LinkJetL2 P s}
    (hu : u ∈ hmTangentSobolevSubspace P s) (t : LinkJetIndex P s) :
    ∀ᵐ p ∂(volume : Measure (Vec 2)), p ∉ P.integrationCell t.2.1 → (u t) p = 0 := by
  let μ : Measure (Vec 2) := volume
  let S : Set (Vec 2) := (P.integrationCell t.2.1)ᶜ
  let L : LinkJetL2 P s →L[ℝ] Lp (Vec 3) 2 (μ.restrict S) :=
    (LpToLpRestrictCLM (Vec 2) (Vec 3) ℝ μ 2 S).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : LinkJetIndex P s => Lp (Vec 3) 2 μ) t)
  have hS : MeasurableSet S := (P.measurableSet_integrationCell t.2.1).compl
  have hzeroRep : ∀ᵐ p ∂(μ.restrict S), (0 : Lp (Vec 3) 2 (μ.restrict S)) p = 0 := by
    filter_upwards [Lp.coeFn_zero (E := Vec 3) (p := 2) (μ := μ.restrict S)] with p hp
    exact hp
  have hclosed : IsClosed (L.toLinearMap.ker : Set (LinkJetL2 P s)) :=
    L.isClosed_ker
  have huKer : u ∈ L.toLinearMap.ker := by
    unfold hmTangentSobolevSubspace at hu
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed hu
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨w, _, _, hw⟩ := hv
    apply LinearMap.mem_ker.mpr
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (v t),
      ae_restrict_of_ae (hw t), ae_restrict_mem hS, hzeroRep] with p hrestrict hjet hcell hz
    change (LpToLpRestrictCLM (Vec 2) (Vec 3) ℝ μ 2 S (v t)) p =
      (0 : Lp (Vec 3) 2 (μ.restrict S)) p
    have hp : p ∉ P.integrationCell t.2.1 := by
      simpa [S] using hcell
    rw [hrestrict, hjet, hz]
    unfold hmWeightedJet
    exact Set.indicator_of_notMem hp _
  have hrestrict : LpToLpRestrictCLM (Vec 2) (Vec 3) ℝ μ 2 S (u t) = 0 := by
    change L u = 0
    exact LinearMap.mem_ker.mp huKer
  have hzero : ∀ᵐ p ∂(μ.restrict S), (u t) p = 0 := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (u t), hzeroRep] with p hp hz
    calc
      (u t) p = (LpToLpRestrictCLM (Vec 2) (Vec 3) ℝ μ 2 S (u t)) p := hp.symm
      _ = (0 : Lp (Vec 3) 2 (μ.restrict S)) p := by rw [hrestrict]
      _ = 0 := hz
  exact (ae_restrict_iff' hS).mp hzero

end Schauder
