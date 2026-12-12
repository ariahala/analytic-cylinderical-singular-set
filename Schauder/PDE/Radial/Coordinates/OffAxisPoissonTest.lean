import Schauder.Analysis.Calculus.SecondDirectionTestIBP

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

private theorem offAxis_contDiffOn_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {w : E → F} {m n} (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ n w Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fderiv ℝ w) Ω :=
  hw.fderiv_of_isOpen hΩ hmn

private theorem offAxis_fderiv_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → F} {x : E} (hw : w =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ w x = 0 := by
  have hzero : HasFDerivAt (fun _ : E => (0 : F)) (0 : E →L[ℝ] F) x := by
    fun_prop
  exact (hw.fderiv_eq (𝕜 := ℝ)).trans hzero.fderiv

private theorem offAxis_second_continuousOn
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set E} {w : E → V} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 2 w Ω) (e : E) :
    ContinuousOn (fun x => fderiv ℝ (fderiv ℝ w) x e e) Ω := by
  have hdw : ContDiffOn ℝ 1 (fderiv ℝ w) Ω :=
    offAxis_contDiffOn_fderiv hΩ hw (by norm_num)
  have hddw : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ w)) Ω :=
    offAxis_contDiffOn_fderiv hΩ hdw (by norm_num)
  have he : ContDiffOn ℝ 0 (fun _ : E => e) Ω := contDiffOn_const
  exact ((hddw.clm_apply he).clm_apply he).continuousOn

private theorem offAxis_integrable_on_support
    {E V : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [NormedAddCommGroup V] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {g : E → V} (hg : ContinuousOn g Ω) (hzero : ∀ x ∉ K, g x = 0) :
    Integrable g μ := by
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact (hg x (hKΩ hx)).continuousAt (hΩ.mem_nhds (hKΩ hx))
    · have heq : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hzero y hy
      exact continuousAt_const.congr heq.symm
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro hK hzero
  exact hc.integrable_of_hasCompactSupport hgc

private theorem offAxis_direction_integrable
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → V} {φ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (e : E) :
    let A (x : E) := fderiv ℝ (fderiv ℝ φ) x e e • u x
    let B (x : E) := φ x • fderiv ℝ (fderiv ℝ u) x e e
    (Integrable A μ ∧ ∀ x ∉ tsupport φ, A x = 0) ∧
      (Integrable B μ ∧ ∀ x ∉ tsupport φ, B x = 0) := by
  intro A B
  have hclosed : IsClosed (tsupport φ) := isClosed_closure
  have hoff {x : E} (hx : x ∉ tsupport φ) :
      ∀ᶠ y in 𝓝 x, y ∉ tsupport φ := hclosed.isOpen_compl.mem_nhds hx
  have hφzero {x : E} (hx : x ∉ tsupport φ) : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hoff hx] with y hy
    by_contra h
    exact hy (subset_closure (show y ∈ Function.support φ from h))
  have hDDφzero {x : E} (hx : x ∉ tsupport φ) :
      fderiv ℝ (fderiv ℝ φ) x = 0 := by
    apply offAxis_fderiv_zero
    filter_upwards [hoff hx] with y hy
    exact offAxis_fderiv_zero (hφzero hy)
  have hAzero (x : E) (hx : x ∉ tsupport φ) : A x = 0 := by
    simp [A, hDDφzero hx]
  have hBzero (x : E) (hx : x ∉ tsupport φ) : B x = 0 := by
    simp [B, (hφzero hx).eq_of_nhds]
  refine ⟨⟨?_, hAzero⟩, ⟨?_, hBzero⟩⟩
  · exact offAxis_integrable_on_support hΩ hφc hφΩ
      ((offAxis_second_continuousOn hΩ hφ e).smul hu.continuousOn) hAzero
  · exact offAxis_integrable_on_support hΩ hφc hφΩ
      (hφ.continuousOn.smul (offAxis_second_continuousOn hΩ hu e)) hBzero

/-- Transfer the coordinate Laplacian from a compactly supported test function
to a vector-valued function that is `C²` on the open integration domain. -/
theorem integral_laplacian_test_eq_offAxis
    {d q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x in Ω, (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
    ∫ x in Ω, φ x • (∑ i : Fin d, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let V := EuclideanSpace ℝ (Fin q)
  let e (i : Fin d) : E := EuclideanSpace.single i 1
  let A (i : Fin d) (x : E) : V := fderiv ℝ (fderiv ℝ φ) x (e i) (e i) • u x
  let B (i : Fin d) (x : E) : V := φ x • fderiv ℝ (fderiv ℝ u) x (e i) (e i)
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by
    first
    | exact le_top
    | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
    | norm_num)
  have hdata (i : Fin d) :
      (Integrable (A i) ∧ ∀ x ∉ tsupport φ, A i x = 0) ∧
        (Integrable (B i) ∧ ∀ x ∉ tsupport φ, B i x = 0) :=
    offAxis_direction_integrable hΩ hu hφ₂.contDiffOn hφc hφΩ (e i)
  have hAi (i : Fin d) : Integrable (A i) := (hdata i).1.1
  have hBi (i : Fin d) : Integrable (B i) := (hdata i).2.1
  have hrestrict (g : E → V) (hzero : ∀ x ∉ tsupport φ, g x = 0) :
      (∫ x in Ω, g x) = ∫ x, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hzero x (fun hs => hx (hφΩ hs)))
  have hdir (i : Fin d) : (∫ x in Ω, A i x) = ∫ x in Ω, B i x := by
    have hi : (∫ x, B i x) = ∫ x, A i x :=
      integral_second_direction_test_eq (N := d) (d := q) (u := u) (φ := φ)
        hΩ (e i) hu hφ₂ hφc hφΩ
    calc
      (∫ x in Ω, A i x) = ∫ x, A i x := hrestrict (A i) (hdata i).1.2
      _ = ∫ x, B i x := hi.symm
      _ = ∫ x in Ω, B i x := (hrestrict (B i) (hdata i).2.2).symm

  have hsum (g : Fin d → E → V) (hg : ∀ i, Integrable (g i)) :
      (∫ x in Ω, ∑ i, g i x) = ∑ i, ∫ x in Ω, g i x := by
    have hi (i : Fin d) : Integrable (g i) (volume.restrict Ω) := (hg i).integrableOn
    first
    | exact integral_finsetSum Finset.univ (fun i _ => hi i)
    | exact integral_finset_sum Finset.univ (fun i _ => hi i)

  change (∫ x in Ω, (∑ i, fderiv ℝ (fderiv ℝ φ) x (e i) (e i)) • u x) =
    ∫ x in Ω, φ x • (∑ i, fderiv ℝ (fderiv ℝ u) x (e i) (e i))
  calc
    _ = (∫ x in Ω, ∑ i, A i x) := by
      simp only [A, Finset.sum_smul]
    _ = ∑ i, ∫ x in Ω, A i x := hsum A hAi
    _ = ∑ i, ∫ x in Ω, B i x := Finset.sum_congr rfl (fun i _ => hdir i)
    _ = (∫ x in Ω, ∑ i, B i x) := (hsum B hBi).symm
    _ = _ := by
      simp only [B, Finset.smul_sum]

end Schauder
