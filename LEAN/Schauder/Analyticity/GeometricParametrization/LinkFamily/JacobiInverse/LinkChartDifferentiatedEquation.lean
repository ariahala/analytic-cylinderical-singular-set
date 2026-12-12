import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyGraphChartTransition
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry
import TauCeti.Analysis.Holder.JetBounds

/-! # Differentiating a scalar-principal chart equation -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped NNReal Topology

noncomputable section

open private exists_holderOnWith_fderiv_comp_of_contDiffAt holderOnWith_fderiv_prodMk from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients

private theorem contDiffOn_chartPartial {l : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : Vec l → F}
    {U : Set (Vec l)} (hU : IsOpen U) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) (j : Fin l) :
    ContDiffOn ℝ m (chartPartial j f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- The equation for a spatial chart partial of a C³ height is obtained by
differentiating its scalar-principal equation and commuting partials. -/
theorem chartPartial_satisfies_differentiated_chart_equation {l d : ℕ}
    {U : Set (Vec l)} (hU : IsOpen U) {u F : Vec l → Vec d}
    {a : Fin l → Fin l → Vec l → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (heq : ∀ q ∈ U, ∑ i, ∑ j, a i j q • chartPartial i (chartPartial j u) q = F q)
    (k : Fin l) (p : Vec l) (hp : p ∈ U) :
    ∑ i, ∑ j, a i j p • chartPartial i (chartPartial j (chartPartial k u)) p =
      chartPartial k F p - ∑ i, ∑ j, chartPartial k (a i j) p • chartPartial i (chartPartial j u) p := by
  let g (i j : Fin l) := chartPartial i (chartPartial j u)
  have hC (i j : Fin l) : ContDiffOn ℝ 1 (g i j) U :=
    contDiffOn_chartPartial hU (contDiffOn_chartPartial hU hu j) i
  have ht (i j : Fin l) : DifferentiableAt ℝ (g i j) p :=
    ((hC i j).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hac (i j : Fin l) : DifferentiableAt ℝ (a i j) p :=
    ((ha i j).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hmixed (i j : Fin l) : chartPartial k (g i j) p =
      chartPartial i (chartPartial j (chartPartial k u)) p := by
    have huj : ContDiffAt ℝ 2 (chartPartial j u) p :=
      (contDiffOn_chartPartial hU hu j).contDiffAt (hU.mem_nhds hp)
    rw [show g i j = chartPartial i (chartPartial j u) from rfl, chartPartial_comm huj k i]
    apply chartPartial_congr_eventuallyEq
    filter_upwards [hU.mem_nhds hp] with q hq
    exact chartPartial_comm ((hu.contDiffAt (hU.mem_nhds hq)).of_le (by norm_num)) k j
  have h0 : (fun q => ∑ i, ∑ j, a i j q • g i j q) =ᶠ[𝓝 p] F := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact heq q hq
  have hsum (i : Fin l) : DifferentiableAt ℝ (fun q => ∑ j, a i j q • g i j q) p :=
    DifferentiableAt.fun_sum fun j _ => (hac i j).smul (ht i j)
  have h := chartPartial_congr_eventuallyEq h0 k
  rw [chartPartial_sum hsum k] at h
  have hentry (i : Fin l) :
      chartPartial k (fun q => ∑ j, a i j q • g i j q) p =
        (∑ j, a i j p • chartPartial i (chartPartial j (chartPartial k u)) p) +
          ∑ j, chartPartial k (a i j) p • g i j p := by
    rw [chartPartial_sum (f := fun j q => a i j q • g i j q)
      (fun j => (hac i j).smul (ht i j)) k, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [chartPartial_smul (ht i j) (hac i j) k, hmixed]
  simp only [hentry, Finset.sum_add_distrib] at h
  exact eq_sub_iff_add_eq.mpr h

private theorem exists_holderOnWith_fderiv_of_linear_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E} {f : E → F}
    (L : F →L[ℝ] G) (hf : ∀ p ∈ K, DifferentiableAt ℝ f p) {β H : ℝ≥0}
    (hH : HolderOnWith H β (fderiv ℝ f) K) :
    ∃ B, HolderOnWith B β (fderiv ℝ (L ∘ f)) K := by
  let T := ContinuousLinearMap.compL ℝ E F G L
  have h := T.lipschitzWith.holderWith.comp_holderOnWith hH
  rw [one_mul] at h
  refine ⟨_, h.congr fun p hp => ?_⟩
  exact (L.fderiv_comp_left (hf p hp)).symm

/-- If the second derivative of a C² function is Hölder, so is the derivative
of any fixed directional chart partial. -/
theorem exists_holderOnWith_fderiv_chartPartial {l : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec l → F} {K : Set (Vec l)}
    (hf : ∀ p ∈ K, ContDiffAt ℝ 2 f p) {β H : ℝ≥0}
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 f) K) (j : Fin l) :
    ∃ B, HolderOnWith B β (fderiv ℝ (chartPartial j f)) K := by
  let L : (Vec l →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j 1)
  have hD (p : Vec l) (hp : p ∈ K) : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf p hp).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact exists_holderOnWith_fderiv_of_linear_comp L hD
    ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two f).mpr hH)

/-- The derivative of a Hessian entry has the Hölder regularity of the third jet. -/
theorem exists_holderOnWith_fderiv_chartPartial_chartPartial {l d : ℕ} {u : Vec l → Vec d}
    {U K : Set (Vec l)} (hU : IsOpen U) (hK : K ⊆ U) (hu : ContDiffOn ℝ 3 u U)
    {β H : ℝ≥0} (hH : HolderOnWith H β (iteratedFDeriv ℝ 3 u) K) (i j : Fin l) :
    ∃ B, HolderOnWith B β (fderiv ℝ (chartPartial i (chartPartial j u))) K := by
  let L : (Vec l [×2]→L[ℝ] Vec d) →L[ℝ] Vec d :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Vec l) (Vec d)
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have hdiff (p : Vec l) (hp : p ∈ U) : ContDiffAt ℝ 3 u p := hu.contDiffAt (hU.mem_nhds hp)
  have hD (p : Vec l) (hp : p ∈ K) : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 u) p :=
    (hdiff p (hK hp)).differentiableAt_iteratedFDeriv (by decide)
  have hcurr : HolderOnWith H β (fderiv ℝ (iteratedFDeriv ℝ 2 u)) K := by
    rw [fderiv_iteratedFDeriv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Vec l) (Vec d)).isometry
      |>.comp_holderOnWith hH
  obtain ⟨B, hB⟩ := exists_holderOnWith_fderiv_of_linear_comp L hD hcurr
  refine ⟨B, hB.congr fun p hp => ?_⟩
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds (hK hp)] with q hq
  rw [chartPartial_chartPartial_eq_fderiv_fderiv_apply ((hdiff q hq).of_le (by decide))]
  simp only [Function.comp_apply, L, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

set_option maxHeartbeats 550000 in
private theorem exists_holderOnWith_fderiv_smul_of_holderOnWith {l d : ℕ}
    {K : Set (Vec l)} (hK : IsCompact K) {a : Vec l → ℝ} {w : Vec l → Vec d} {β : ℝ≥0}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (ha : ∀ p ∈ K, ContDiffAt ℝ 1 a p)
    (hw : ∀ p ∈ K, ContDiffAt ℝ 1 w p)
    {A W : ℝ≥0} (hA : HolderOnWith A β (fderiv ℝ a) K)
    (hW : HolderOnWith W β (fderiv ℝ w) K) :
    ∃ B, HolderOnWith B β (fderiv ℝ (fun p => a p • w p)) K := by
  let pair (p : Vec l) : ℝ × Vec d := (a p, w p)
  let smul : ℝ × Vec d → Vec d := fun v => v.1 • v.2
  have hP (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 1 pair p := (ha p hp).prodMk (hw p hp)
  have hPh := holderOnWith_fderiv_prodMk (fun p hp => (ha p hp).differentiableAt one_ne_zero)
    (fun p hp => (hw p hp).differentiableAt one_ne_zero) hA hW
  have hs : ContDiff ℝ 2 smul := contDiff_smul
  change ∃ B, HolderOnWith B β (fderiv ℝ (smul ∘ pair)) K
  exact exists_holderOnWith_fderiv_comp_of_contDiffAt (f := pair) (g := smul) hK hβ hβ₁
    hP hPh (fun _ _ => hs.contDiffAt)

/-- On a compact subchart, the first derivative of the differentiated
forcing is Hölder if the third height jet and second data jets are Hölder. -/
theorem exists_holderOnWith_fderiv_differentiated_chart_forcing {l d : ℕ}
    {U K : Set (Vec l)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u F : Vec l → Vec d} {a : Fin l → Fin l → Vec l → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (hF : ContDiffOn ℝ 2 F U) {β H : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 3 u) K)
    (hDa : ∀ i j, ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 2 (a i j)) K)
    (hDF : ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 2 F) K) (k : Fin l) :
    ∃ B, HolderOnWith B β (fderiv ℝ (fun p => chartPartial k F p -
      ∑ i, ∑ j, chartPartial k (a i j) p • chartPartial i (chartPartial j u) p)) K := by
  classical
  let w (i j : Fin l) := chartPartial i (chartPartial j u)
  let z (i j : Fin l) := chartPartial k (a i j)
  let g (i j : Fin l) (q : Vec l) := z i j q • w i j q
  have hCs (i j : Fin l) : ContDiffOn ℝ 1 (z i j) U := contDiffOn_chartPartial hU (ha i j) k
  have hCw (i j : Fin l) : ContDiffOn ℝ 1 (w i j) U :=
    contDiffOn_chartPartial hU (contDiffOn_chartPartial hU hu j) i
  have hCg (i j : Fin l) : ContDiffOn ℝ 1 (g i j) U := (hCs i j).smul (hCw i j)
  have hCg' (i j : Fin l) (p : Vec l) (hp : p ∈ K) : DifferentiableAt ℝ (g i j) p :=
    ((hCg i j).contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt one_ne_zero
  have hFit : ContDiffOn ℝ 1 (chartPartial k F) U := contDiffOn_chartPartial hU hF k
  obtain ⟨L, hL⟩ := hDF
  obtain ⟨D, hD⟩ := exists_holderOnWith_fderiv_chartPartial
    (fun p hp => hF.contDiffAt (hU.mem_nhds (hKU hp))) hL k
  have hg (i j : Fin l) : ∃ B, HolderOnWith B β (fderiv ℝ (g i j)) K := by
    obtain ⟨A, hA⟩ := hDa i j
    obtain ⟨A', hA'⟩ := exists_holderOnWith_fderiv_chartPartial
      (fun p hp => (ha i j).contDiffAt (hU.mem_nhds (hKU hp))) hA k
    obtain ⟨W, hW⟩ := exists_holderOnWith_fderiv_chartPartial_chartPartial hU hKU hu hH i j
    exact exists_holderOnWith_fderiv_smul_of_holderOnWith hK hβ hβ₁
      (fun p hp => (hCs i j).contDiffAt (hU.mem_nhds (hKU hp)))
      (fun p hp => (hCw i j).contDiffAt (hU.mem_nhds (hKU hp))) hA' hW
  choose B hB using hg
  have hsum (i : Fin l) : HolderOnWith (∑ j, B i j) β
      (fun p => ∑ j, fderiv ℝ (g i j) p) K := by
    apply HolderWith.restrict_iff.mp
    exact HolderWith.sum fun j _ => HolderWith.restrict_iff.mpr (hB i j)
  have hsum2 : HolderOnWith (∑ i, ∑ j, B i j) β
      (fun p => ∑ i, ∑ j, fderiv ℝ (g i j) p) K := by
    apply HolderWith.restrict_iff.mp
    exact HolderWith.sum fun i _ => HolderWith.restrict_iff.mpr (hsum i)
  refine ⟨_, (hD.sub hsum2).congr fun p hp => ?_⟩
  have hdd : DifferentiableAt ℝ (chartPartial k F) p :=
    (hFit.contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt one_ne_zero
  have hgsum (i : Fin l) : DifferentiableAt ℝ (fun q => ∑ j, g i j q) p :=
    DifferentiableAt.fun_sum fun j _ => hCg' i j p hp
  have hgsum2 : DifferentiableAt ℝ (fun q => ∑ i, ∑ j, g i j q) p :=
    DifferentiableAt.fun_sum fun i _ => hgsum i
  symm
  change fderiv ℝ (fun q => chartPartial k F q - ∑ i, ∑ j, g i j q) p = _
  rw [fderiv_fun_sub hdd hgsum2, fderiv_fun_sum (fun i _ => hgsum i)]
  simp only [fderiv_fun_sum (fun j _ => hCg' _ j p hp), Pi.sub_apply]

end

end Schauder.Analyticity
