import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-! # Pointwise evaluation of analytic Sobolev families -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology ZeroAtInfty

variable {E P : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

/-- Evaluation of the continuous representative in a Sobolev space above
the pointwise embedding threshold. -/
noncomputable def wkpPointEvalL (hk : finrank ℝ E < 2 * k) (x : E) :
    Wkp (volume : Measure E) ⊤ 2 k →L[ℝ] ℝ where
  toFun u := Wkp.toZeroAtInfty hk u x
  map_add' u v := by rw [map_add, add_apply]
  map_smul' c u := by rw [map_smul, smul_apply, RingHom.id_apply]
  cont :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (ZeroAtInftyContinuousMap.isometry_toBCF (α := E) (β := ℝ)).continuous).comp
      (Wkp.toZeroAtInfty hk).continuous

@[simp] theorem wkpPointEvalL_apply (hk : finrank ℝ E < 2 * k) (x : E)
    (u : Wkp (volume : Measure E) ⊤ 2 k) :
    wkpPointEvalL hk x u = Wkp.toZeroAtInfty hk u x := rfl

/-- The embedding operator norm bounds evaluation uniformly in the point. -/
theorem norm_wkpPointEvalL_le (hk : finrank ℝ E < 2 * k) (x : E) :
    ‖wkpPointEvalL hk x‖ ≤ ‖Wkp.toZeroAtInfty (E := E) hk‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Wkp.toZeroAtInfty (E := E) hk).opNorm_nonneg
  intro u
  rw [wkpPointEvalL_apply]
  exact ((Wkp.toZeroAtInfty hk u).toBCF.norm_coe_le_norm x).trans
    ((Wkp.toZeroAtInfty hk).le_opNorm u)

/-- On an open set, any continuous representative of a whole-space Sobolev
field agrees with its canonical point evaluation there. -/
theorem wkpPointEvalL_eq_of_value_ae_eq_on (hk : finrank ℝ E < 2 * k)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContinuousOn f Ω)
    {u : Wkp (volume : Measure E) ⊤ 2 k}
    (hu : (Wkp.value k u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f)
    {x : E} (hx : x ∈ Ω) :
    wkpPointEvalL hk x u = f x := by
  have hcanon : (Wkp.value k u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] Wkp.toZeroAtInfty hk u :=
    ae_restrict_of_ae (Wkp.value_ae_eq_toZeroAtInfty hk u)
  exact Measure.eqOn_open_of_ae_eq (hcanon.symm.trans hu) hΩ
    (Wkp.toZeroAtInfty hk u).continuous.continuousOn hf hx

variable {F : P → Wkp (volume : Measure E) ⊤ 2 k} {g : P → E → ℝ}
    {U : Set P} {Ω : Set E} {b : P} {x : E}

omit [NormedSpace ℝ P] in
private theorem eventuallyEq_wkpPointEvalL_of_continuousRep (hk : finrank ℝ E < 2 * k)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (Wkp.value k (F a) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g a) :
    (fun a => g a x) =ᶠ[𝓝 b] (wkpPointEvalL hk x) ∘ F := by
  filter_upwards [hU] with a ha
  exact (wkpPointEvalL_eq_of_value_ae_eq_on hk hΩ (hrep a ha).1 (hrep a ha).2 hx).symm

/-- A continuous spatial representative of a Sobolev-analytic family is
analytic in the parameter at every point where it represents the field. -/
theorem analyticAt_of_wkpContinuousRep (hk : finrank ℝ E < 2 * k)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hF : AnalyticAt ℝ F b)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (Wkp.value k (F a) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g a) :
    AnalyticAt ℝ (fun a => g a x) b :=
  (((wkpPointEvalL hk x).analyticAt (F b)).comp hF).congr
    (eventuallyEq_wkpPointEvalL_of_continuousRep hk hU hΩ hx hrep).symm

/-- Parameter differentiation and Sobolev evaluation commute for a
continuous spatial representative. -/
theorem hasFDerivAt_of_wkpContinuousRep (hk : finrank ℝ E < 2 * k)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    {F' : P →L[ℝ] Wkp (volume : Measure E) ⊤ 2 k} (hF : HasFDerivAt F F' b)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (Wkp.value k (F a) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g a) :
    HasFDerivAt (fun a => g a x) ((wkpPointEvalL hk x).comp F') b :=
  (((wkpPointEvalL hk x).hasFDerivAt).comp b hF).congr_of_eventuallyEq
    (eventuallyEq_wkpPointEvalL_of_continuousRep hk hU hΩ hx hrep)

/-- Evaluation commutes with every available iterated parameter derivative. -/
theorem iteratedFDeriv_wkpContinuousRep_apply (hk : finrank ℝ E < 2 * k)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (m : ℕ) (hF : ContDiffAt ℝ m F b)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (Wkp.value k (F a) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] g a)
    (d : Fin m → P) :
    iteratedFDeriv ℝ m (fun a => g a x) b d =
      wkpPointEvalL hk x (iteratedFDeriv ℝ m F b d) := by
  have heq := (eventuallyEq_wkpPointEvalL_of_continuousRep hk hU hΩ hx hrep).iteratedFDeriv ℝ m
  rw [heq.eq_of_nhds, (wkpPointEvalL hk x).iteratedFDeriv_comp_left hF le_rfl]
  rfl

end Schauder.Analyticity
