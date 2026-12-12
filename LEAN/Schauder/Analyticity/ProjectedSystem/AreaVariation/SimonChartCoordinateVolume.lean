import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEuclideanSupportChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Euclidean volume in radial, spine and link-chart coordinates -/

namespace Schauder.Analyticity

open MeasureTheory Set

private theorem volumePreserving_cast_source {m m' : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
    {L : Vec m' ≃L[ℝ] Y} (h : m = m') (hL : MeasurePreserving L volume volume) :
    MeasurePreserving ((congrArg (fun j => Vec j ≃L[ℝ] Y) h).mpr L) volume volume := by
  subst m'
  exact hL

/-- The physical chart's source coordinate equivalence preserves Euclidean
volume, including when a spine or an angular block has dimension zero. -/
theorem volumePreserving_simonEuclideanChartCoords {k l : ℕ} (n : ℕ) (hk : k = l+1) :
    MeasurePreserving (simonEuclideanChartCoords n hk) volume volume := by
  let r₁ : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let b := (splitCoords 1 n).trans (r₁.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  let L := (splitCoords (1+n) l).trans (b.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec l)))
  have hr : MeasurePreserving r₁ volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hb : MeasurePreserving b volume volume := (hr.prod (MeasurePreserving.id (volume : Measure (Vec n)))).comp
    (finAddEquivProd_volume_and_norm 1 n).1
  have hL : MeasurePreserving L volume volume := (hb.prod (MeasurePreserving.id (volume : Measure (Vec l)))).comp
    (finAddEquivProd_volume_and_norm (1+n) l).1
  have hdim : k+n = (1+n)+l := by omega
  exact volumePreserving_cast_source hdim hL

end Schauder.Analyticity
