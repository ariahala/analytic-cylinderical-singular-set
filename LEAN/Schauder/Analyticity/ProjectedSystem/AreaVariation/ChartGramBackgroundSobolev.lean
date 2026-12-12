import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartSobolevCutoff
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartSmooth
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetric
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Smooth chart coefficients in the Sobolev area algebra -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace NNReal

variable {l d n m : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)} {K U S : Set (Vec l)}

/-- A fixed cutoff identically one on the inner chart represents any smooth scalar
coefficient there by a whole-space Sobolev element. -/
theorem exists_cutoffSobolev_of_contDiffOn (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hα : α ≤ 1)
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (T : CkHolderSpaceOn m α Ω ℝ →L[ℝ] H^{(m : ℝ)}(Vec l)) (χ : Vec l → ℝ)
    (hT : ∀ F, (fun x => inclusionLp (Nat.cast_nonneg m) (T F) x) =ᵐ[volume]
      fun x => ((χ x • F.extend x : ℝ) : ℂ)) (hχ : ∀ x ∈ S, χ x = 1)
    (f : Vec l → ℝ) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ∃ a : H^{(m : ℝ)}(Vec l), ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
      inclusionLp (Nat.cast_nonneg m) a x = (f x : ℂ) := by
  let F : CkHolderSpaceOn m α Ω ℝ := contDiffChartHolder Ω hΩK hKU hK hKconv hU hα f hf
  refine ⟨T F,?_⟩
  filter_upwards [ae_restrict_of_ae (hT F), ae_restrict_mem hS] with x hx hxS
  let x' : Ω := ⟨x,hSΩ hxS⟩
  have hext : F.extend x = F x' := F.extend_apply x'
  have hEval : F x' = f x := contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα f hf x'
  rw [hx, hχ x hxS, one_smul, hext, hEval]

/-- The inverse Gram and area coefficients of a smooth fixed regular frame have
exact representatives in the angular Sobolev algebra on the inner chart. -/
theorem exists_cutoffSobolevGramBackground (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hα : α ≤ 1)
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (T : CkHolderSpaceOn m α Ω ℝ →L[ℝ] H^{(m : ℝ)}(Vec l)) (χ : Vec l → ℝ)
    (hT : ∀ F, (fun x => inclusionLp (Nat.cast_nonneg m) (T F) x) =ᵐ[volume]
      fun x => ((χ x • F.extend x : ℝ) : ℂ)) (hχ : ∀ x ∈ S, χ x = 1)
    (f : Vec l → Fin n → Vec d) (hf : ∀ j, ContDiffOn ℝ (m + 1 : ℕ) (fun x => f x j) U)
    (hInd : ∀ x ∈ U, LinearIndependent ℝ (f x)) :
    let c (x : Vec l) := (Matrix.gram ℝ (f x)).det
    ∃ (A : Fin n → Fin n → H^{(m : ℝ)}(Vec l)) (a aInv : H^{(m : ℝ)}(Vec l)),
      (∀ᵐ x ∂(volume : Measure (Vec l)).restrict S, ∀ i j,
        inclusionLp (Nat.cast_nonneg m) (A i j) x = (((Matrix.gram ℝ (f x))⁻¹ i j : ℝ) : ℂ)) ∧
      (∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
        inclusionLp (Nat.cast_nonneg m) a x = (Real.sqrt (c x) : ℂ)) ∧
      ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
        inclusionLp (Nat.cast_nonneg m) aInv x = ((Real.sqrt (c x))⁻¹ : ℝ) := by
  let c (x : Vec l) := (Matrix.gram ℝ (f x)).det
  have hPositive (x : Vec l) (hx : x ∈ U) : 0 < c x :=
    (Matrix.posDef_gram_of_linearIndependent (hInd x hx)).det_pos
  have hColumn (j : Fin n) (x : Vec l) (hx : x ∈ U) :
      ContDiffAt ℝ (m + 1 : ℕ) (fun y => f y j) x := (hf j).contDiffAt (hU.mem_nhds hx)
  have hc (x : Vec l) (hx : x ∈ U) : ContDiffAt ℝ (m + 1 : ℕ) c x := by
    simp only [c, Matrix.det_apply', Matrix.gram_apply]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    exact contDiffAt_prod fun j _ => (hColumn (σ j) x hx).inner ℝ (hColumn j x hx)
  have hSqrt (x : Vec l) (hx : x ∈ U) : ContDiffAt ℝ (m + 1 : ℕ) (fun y => Real.sqrt (c y)) x :=
    (hc x hx).sqrt (hPositive x hx).ne'
  have hInverse (i j : Fin n) : ContDiffOn ℝ (m + 1 : ℕ)
      (fun x => (Matrix.gram ℝ (f x))⁻¹ i j) U := by
    intro x hx
    have hF : ContDiffAt ℝ (m + 1 : ℕ) f x := contDiffAt_pi.mpr fun j => hColumn j x hx
    exact (((analyticAt_inverseGram_apply (hPositive x hx).ne' i j).contDiffAt).comp x hF).contDiffWithinAt
  have hScalar (g : Vec l → ℝ) (hg : ContDiffOn ℝ (m + 1 : ℕ) g U) :=
    exists_cutoffSobolev_of_contDiffOn hΩK hKU hK hKconv hU hα hS hSΩ T χ hT hχ g hg
  choose A hA using fun i j => hScalar _ (hInverse i j)
  obtain ⟨a,ha⟩ := hScalar _ (fun x hx => (hSqrt x hx).contDiffWithinAt)
  obtain ⟨aInv,haInv⟩ := hScalar _ (fun x hx =>
    ((hSqrt x hx).inv (Real.sqrt_pos.mpr (hPositive x hx)).ne').contDiffWithinAt)
  exact ⟨A,a,aInv,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i)),ha,haInv⟩

end Schauder.Analyticity
