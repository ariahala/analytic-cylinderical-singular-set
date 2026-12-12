import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Schauder

open MeasureTheory
open scoped ENNReal

/-- Every component in the completed angular Sobolev jet vanishes almost
everywhere off its assigned integration cell. -/
theorem ae_eq_zero_off_integrationCell_linkSobolev {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (u : LinkSobolev A s) (t : LinkJetIndex A s) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), p ∉ A.integrationCell t.2.1 → (u.val t) p = 0 := by
  let μ : Measure (Vec l) := volume
  let S : Set (Vec l) := (A.integrationCell t.2.1)ᶜ
  let L : LinkJetL2 A s →L[ℝ] Lp (Vec d) 2 (μ.restrict S) :=
    (LpToLpRestrictCLM (Vec l) (Vec d) ℝ μ 2 S).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : LinkJetIndex A s => Lp (Vec d) 2 μ) t)
  have hS : MeasurableSet S := (A.measurableSet_integrationCell t.2.1).compl
  have hzeroRep : ∀ᵐ p ∂(μ.restrict S), (0 : Lp (Vec d) 2 (μ.restrict S)) p = 0 := by
    filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := μ.restrict S)] with p hp
    exact hp
  have hvanish {v : LinkJetL2 A s} (hv : v ∈ smoothLinkJets A s) : L v = 0 := by
    obtain ⟨w, hw⟩ := hv
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (v t),
      ae_restrict_of_ae (hw t), ae_restrict_mem hS, hzeroRep] with p hrestrict hjet hcell hz
    change (LpToLpRestrictCLM (Vec l) (Vec d) ℝ μ 2 S (v t)) p =
      (0 : Lp (Vec d) 2 (μ.restrict S)) p
    have hp : p ∉ A.integrationCell t.2.1 := by
      simpa [S] using hcell
    rw [hrestrict, hjet, hz]
    change (A.integrationCell t.2.1).indicator
      (fun q => Real.sqrt (Real.sqrt (linkChartMetric (A.param t.2.1) q).det) •
        linkFrameJet (A.param t.2.1) w.val t.1.val t.2.2 q) p = 0
    exact Set.indicator_of_notMem hp _
  have hspan : Submodule.span ℝ (smoothLinkJets A s) ≤ L.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    exact LinearMap.mem_ker.mpr (hvanish hv)
  have hclosed : IsClosed (L.toLinearMap.ker : Set (LinkJetL2 A s)) :=
    L.isClosed_ker
  have huKer : u.val ∈ L.toLinearMap.ker :=
    Submodule.topologicalClosure_minimal _ hspan hclosed u.property
  have hrestrict : LpToLpRestrictCLM (Vec l) (Vec d) ℝ μ 2 S (u.val t) = 0 := by
    change L u.val = 0
    exact LinearMap.mem_ker.mp huKer
  have hzero : ∀ᵐ p ∂(μ.restrict S), (u.val t) p = 0 := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (u.val t), hzeroRep] with p hp hz
    calc
      (u.val t) p = (LpToLpRestrictCLM (Vec l) (Vec d) ℝ μ 2 S (u.val t)) p := hp.symm
      _ = (0 : Lp (Vec d) 2 (μ.restrict S)) p := by rw [hrestrict]
      _ = 0 := hz
  exact (ae_restrict_iff' hS).mp hzero

end Schauder
