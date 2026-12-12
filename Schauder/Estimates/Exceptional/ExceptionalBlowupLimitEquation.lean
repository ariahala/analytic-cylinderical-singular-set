import Schauder.Estimates.Exceptional.ExceptionalBlowupLimit
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian
import Schauder.SuperlinearEstimate

/-! The normalized equation passes to the local limit of blow-up jets. -/

namespace Schauder

open Filter Set
open scoped Topology

/-- The locally uniform limit of the rescaled functions and their jets
solves the homogeneous equation when the sources converge to zero. -/
theorem exceptional_equation_of_locallyUniform_jet_limits {n k : ℕ} {c : ℝ}
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) {u f : ℕ → Point n → ℝ} {v : Point n → ℝ}
    {G : Point n → (Point n →L[ℝ] ℝ)}
    {H : Point n → (Point n →L[ℝ] (Point n →L[ℝ] ℝ))}
    (hreg : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y ∈ U, ContDiffAt ℝ 2 (u j) y)
    (hv : TendstoLocallyUniformlyOn u v atTop Ω)
    (hG : TendstoLocallyUniformlyOn (fun j => fderiv ℝ (u j)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun j => fderiv ℝ (fderiv ℝ (u j))) H atTop Ω)
    (hEq : ∀ x ∈ Ω, ∀ᶠ j in atTop,
      normalizedSuperlinearBase k (u j) x + c * u j x = f j x)
    (hf : ∀ x ∈ Ω, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    ContDiffOn ℝ 2 v Ω ∧ ∀ x ∈ Ω, normalizedSuperlinearBase k v x + c * v x = 0 := by
  obtain ⟨hvc, hG_eq, hH_eq⟩ := contDiffOn_two_of_locallyUniform_jet_limits hΩ hreg hv hG hH
  refine ⟨hvc, ?_⟩
  intro x hx
  let r := radialDir n
  let A (z : Point n →L[ℝ] (Point n →L[ℝ] ℝ)) :=
    z r r + ∑ i : Fin n, z (tangentDir i) (tangentDir i)
  have hEval (a : Point n) : Continuous (fun z : Point n →L[ℝ] (Point n →L[ℝ] ℝ) => z a a) :=
    (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp
      (ContinuousLinearMap.apply ℝ (Point n →L[ℝ] ℝ) a).continuous
  have hA : Continuous A := by
    dsimp only [A]
    exact (hEval r).add (continuous_finsetSum _ fun i _ => hEval (tangentDir i))
  have hval := hv.tendsto_at hx
  have hfirst := (ContinuousLinearMap.apply ℝ ℝ r).continuous.continuousAt.tendsto.comp
    (hG.tendsto_at hx)
  have h2 := hA.continuousAt.tendsto.comp (hH.tendsto_at hx)
  have hlim := (((h2.const_mul (x.1 ^ 2)).add
    (hfirst.const_mul (((k : ℝ) + 1) * x.1))).add (hval.const_mul c))
  have he_apply (w : Point n → ℝ) (hw : ContDiffAt ℝ 2 w x) :
      normalizedSuperlinearBase k w x =
      x.1 ^ 2 * A (fderiv ℝ (fderiv ℝ w) x) +
        (((k : ℝ) + 1) * x.1) * fderiv ℝ w x r := by
    simp only [normalizedSuperlinearBase, dirDeriv_dirDeriv_eq_secondFDeriv hw]
    rfl
  have hv_eq := he_apply v (hvc.contDiffAt (hΩ.mem_nhds hx))
  rw [hG_eq hx, hH_eq hx] at hv_eq
  have hl : Tendsto (fun j => normalizedSuperlinearBase k (u j) x + c * u j x) atTop
      (𝓝 (normalizedSuperlinearBase k v x + c * v x)) := by
    rw [hv_eq]
    refine hlim.congr' ?_
    obtain ⟨U, hU, hUtail⟩ := hreg x hx
    filter_upwards [hUtail] with j hj
    have hju := he_apply (u j) (hj x (mem_of_mem_nhds hU))
    change _ + _ + _ = normalizedSuperlinearBase k (u j) x + c * u j x
    rw [hju]
    rfl
  exact tendsto_nhds_unique (hl.congr' (hEq x hx)) (hf x hx)

end Schauder
