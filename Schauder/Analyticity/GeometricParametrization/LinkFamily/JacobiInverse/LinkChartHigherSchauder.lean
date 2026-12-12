import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartQuotientCompactness
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartSpatialDerivative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartThirdDerivative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartDifferentiatedEquation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientData
import TauCeti.Analysis.Holder.JetBounds

/-! # The next spatial gains for the scalar-principal chart system -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti.PDE
open scoped NNReal Topology

noncomputable section

private theorem exists_holderOnWith_iteratedFDeriv_of_linear_coordinates
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} [Fintype ι] (L : ι → F →L[ℝ] G) (R : ι → G →L[ℝ] F)
    (hR : ∀ v, ∑ i, R i (L i v) = v)
    {m : ℕ} {u : E → F} {U K : Set E} (hU : IsOpen U) (hK : K ⊆ U)
    (hu : ContDiffOn ℝ m u U) {β : ℝ≥0}
    (hL : ∀ i, ∃ B, HolderOnWith B β (iteratedFDeriv ℝ m (L i ∘ u)) K) :
    ∃ B, HolderOnWith B β (iteratedFDeriv ℝ m u) K := by
  classical
  choose B hB using hL
  let T (i : ι) := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin m => E) G F (R i)
  have hTerm (i : ι) : HolderOnWith (‖T i‖₊ * B i) β
      (fun p => T i (iteratedFDeriv ℝ m (L i ∘ u) p)) K := by
    refine HolderOnWith.of_dist_le fun p hp q hq => ?_
    calc
      _ ≤ ‖T i‖₊ * dist (iteratedFDeriv ℝ m (L i ∘ u) p)
          (iteratedFDeriv ℝ m (L i ∘ u) q) := (T i).lipschitzWith.dist_le_mul _ _
      _ ≤ ‖T i‖₊ * (B i * dist p q ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left ((hB i).dist_le hp hq) (norm_nonneg _)
      _ = _ := by rw [NNReal.coe_mul, mul_assoc]
  have hSum : HolderOnWith (∑ i, ‖T i‖₊ * B i) β
      (fun p => ∑ i, T i (iteratedFDeriv ℝ m (L i ∘ u) p)) K := by
    apply HolderWith.restrict_iff.mp
    exact HolderWith.sum fun i _ => HolderWith.restrict_iff.mpr (hTerm i)
  refine ⟨_, hSum.congr fun p hp => ?_⟩
  symm
  have hpU := hU.mem_nhds (hK hp)
  have huAt : ContDiffAt ℝ m u p := hu.contDiffAt hpU
  have hLAt (i : ι) : ContDiffAt ℝ m (L i ∘ u) p :=
    (L i).contDiff.contDiffAt.comp p huAt
  have hEq : u = fun q => ∑ i, R i (L i (u q)) := funext fun q => (hR (u q)).symm
  calc
    iteratedFDeriv ℝ m u p = iteratedFDeriv ℝ m (fun q => ∑ i, R i (L i (u q))) p :=
      congrArg (fun f : E → F => iteratedFDeriv ℝ m f p) hEq
    _ = ∑ i, iteratedFDeriv ℝ m (R i ∘ (L i ∘ u)) p :=
      iteratedFDeriv_fun_sum_apply (fun i _ => (R i).contDiff.contDiffAt.comp p (hLAt i))
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (R i).iteratedFDeriv_comp_left (hLAt i) le_rfl

private theorem exists_holderOnWith_iteratedFDeriv_of_ambient_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d m : ℕ}
    {u : E → Vec d} {U K : Set E} (hU : IsOpen U) (hK : K ⊆ U)
    (hu : ContDiffOn ℝ m u U) {β : ℝ≥0}
    (hcoord : ∀ i : Fin d, ∃ B,
      HolderOnWith B β (iteratedFDeriv ℝ m (fun x => u x i)) K) :
    ∃ B, HolderOnWith B β (iteratedFDeriv ℝ m u) K := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let L (i : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  let R (i : Fin d) : ℝ →L[ℝ] Vec d := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  apply exists_holderOnWith_iteratedFDeriv_of_linear_coordinates L R _ hU hK hu hcoord
  intro v
  exact b.sum_repr v

private theorem exists_holderOnWith_iteratedFDeriv_succ_of_chartPartials
    {l d m : ℕ} {u : Vec l → Vec d} {U K : Set (Vec l)} (hU : IsOpen U)
    (hK : K ⊆ U) (hu : ContDiffOn ℝ (m + 1 : ℕ) u U) {β : ℝ≥0}
    (hpart : ∀ i : Fin l, ∃ B,
      HolderOnWith B β (iteratedFDeriv ℝ m (chartPartial i u)) K) :
    ∃ B, HolderOnWith B β (iteratedFDeriv ℝ (m + 1) u) K := by
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  let L (i : Fin l) : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
    ContinuousLinearMap.apply ℝ (Vec d) (b i)
  let R (i : Fin l) : Vec d →L[ℝ] (Vec l →L[ℝ] Vec d) :=
    ContinuousLinearMap.smulRightL ℝ (Vec l) (Vec d) (EuclideanSpace.proj i)
  have hR (v : Vec l →L[ℝ] Vec d) : ∑ i, R i (L i v) = v := by
    apply ContinuousLinearMap.ext
    intro x
    have hproj (i : Fin l) : (EuclideanSpace.proj i) x = b.repr x i := rfl
    simpa only [sum_apply, R, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      hproj, L, ContinuousLinearMap.apply_apply, map_sum, map_smul] using
      congrArg v (b.sum_repr x)
  have hu' : ContDiffOn ℝ m (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hU (by simp)
  have hpart' (i : Fin l) :
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ m (L i ∘ fderiv ℝ u)) K := by
    have heq : L i ∘ fderiv ℝ u = chartPartial i u := by
      funext x
      simp only [Function.comp_apply, L, ContinuousLinearMap.apply_apply, b, chartPartial,
        EuclideanSpace.basisFun_apply]
    rw [heq]
    exact hpart i
  obtain ⟨B, hB⟩ :=
    exists_holderOnWith_iteratedFDeriv_of_linear_coordinates L R hR hU hK hu' hpart'
  exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mpr hB⟩

/-- The spatial difference-quotient gain gives Hölder control of the third
derivative as well as continuity of that derivative. -/
theorem contDiffOn_three_and_holderOnWith_of_elliptic_chart_equation {n d : ℕ}
    {c : Vec (n + 1)} {r lam Λ : ℝ} {β H : ℝ≥0} (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1)
    {u F : Vec (n + 1) → Vec d} {a : Fin (n + 1) → Fin (n + 1) → Vec (n + 1) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball c (4 * r)))
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball c (4 * r)))
    (hF : ContDiffOn ℝ 1 F (ball c (4 * r)))
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 u) (closedBall c (3 * r)))
    (hDa : ∀ i j, ∃ K, HolderOnWith K β (fderiv ℝ (a i j)) (closedBall c (3 * r)))
    (hDF : ∃ K, HolderOnWith K β (fderiv ℝ F) (closedBall c (3 * r)))
    (heq : ∀ x ∈ closedBall c (3 * r), ∑ i, ∑ j, a i j x • chartPartial i (chartPartial j u) x = F x)
    (hell : UniformlyEllipticOn (ball c (2 * r)) (fun x => Matrix.of fun i j => a i j x) lam Λ) :
    ContDiffOn ℝ 3 u (ball c (r / 2)) ∧
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 3 u) (ball c (r / 2)) := by
  let U := ball c (r / 2)
  have h34 : closedBall c (3 * r) ⊆ ball c (4 * r) := closedBall_subset_ball (by linarith)
  have h14 : U ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  let L (j : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hpart (j : Fin d) (k : Fin (n + 1)) :
      ContDiffOn ℝ 2 (chartPartial k (L j ∘ u)) U ∧
        ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 2 (chartPartial k (L j ∘ u))) U := by
    have hz := (L j).contDiff.comp_contDiffOn hu
    obtain ⟨Kz, hKz⟩ := exists_holderOnWith_hessian_linear_comp (L j)
      (fun x hx => hu.contDiffAt (isOpen_ball.mem_nhds (h34 hx))) hH
    obtain ⟨Kf, hKf⟩ := hDF
    have hKL := exists_holderOnWith_fderiv_linear_comp (L j)
      (fun x hx => (hF.contDiffAt (isOpen_ball.mem_nhds (h34 hx))).differentiableAt one_ne_zero) hKf
    have hcoord (x : Vec (n + 1)) (hx : x ∈ closedBall c (3 * r)) :
        ∑ i, ∑ b, a i b x * chartPartial i (chartPartial b (L j ∘ u)) x = (L j ∘ F) x := by
      have h := congrArg (L j) (heq x hx)
      simp only [map_sum, map_smul, smul_eq_mul] at h
      simpa only [Function.comp_def, chartPartial_chartPartial_comp_linearFunctional
        isOpen_ball hu (L j) (h34 hx)] using h
    obtain ⟨B, hB⟩ := exists_holderOnWith_hessian_chartDiffQuot hr hβ hβ₁ k hz ha
      ((L j).contDiff.comp_contDiffOn hF) hKz hDa hKL hcoord hell
    have h3 : ball c (3 * r) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
    have h := contDiffOn_two_and_holder_chartPartial_of_differenceQuotients hr (hz.mono h3) k hβ hB
    exact ⟨h.1, B, h.2⟩
  have hC3 : ContDiffOn ℝ 3 u U :=
    contDiffOn_succ_of_chartPartial_coordinates isOpen_ball ((hu.mono h14).differentiableOn (by decide)) 2
      (fun j k => (hpart j k).1)
  refine ⟨hC3, exists_holderOnWith_iteratedFDeriv_succ_of_chartPartials isOpen_ball Subset.rfl hC3 ?_⟩
  intro k
  have hC2 : ContDiffOn ℝ 2 (chartPartial k u) U :=
    (hC3.fderiv_of_isOpen isOpen_ball (by decide)).clm_apply contDiffOn_const
  apply exists_holderOnWith_iteratedFDeriv_of_ambient_coordinates isOpen_ball Subset.rfl hC2
  intro j
  have hE : EqOn (fun x => chartPartial k u x j) (chartPartial k (L j ∘ u)) U := by
    intro x hx
    have hd := (hu.contDiffAt (isOpen_ball.mem_nhds (h14 hx))).differentiableAt (by decide)
    simp only [chartPartial, (L j).fderiv_comp_left hd, ContinuousLinearMap.comp_apply, L]
    rfl
  obtain ⟨B, hB⟩ := (hpart j k).2
  refine ⟨B, hB.congr fun x hx => ?_⟩
  have he : chartPartial k (L j ∘ u) =ᶠ[𝓝 x] fun y => chartPartial k u y j := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hE hy).symm
  exact (he.iteratedFDeriv ℝ 2).eq_of_nhds

open private contDiffOn_chartPartial from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartDifferentiatedEquation
open private exists_holderOnWith_of_contDiffAt from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients

private theorem exists_holderOnWith_iteratedFDeriv_linear_postcomp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set E} {f : E → F} {s : ℕ} (L : F →L[ℝ] G)
    (hf : ∀ p ∈ K, ContDiffAt ℝ s f p) {β H : ℝ≥0}
    (hH : HolderOnWith H β (iteratedFDeriv ℝ s f) K) :
    ∃ B, HolderOnWith B β (iteratedFDeriv ℝ s (L ∘ f)) K := by
  let T := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin s => E) F G L
  refine ⟨‖T‖₊ * H, HolderOnWith.of_dist_le fun p hp q hq => ?_⟩
  rw [L.iteratedFDeriv_comp_left (hf p hp) le_rfl, L.iteratedFDeriv_comp_left (hf q hq) le_rfl]
  calc
    _ ≤ ‖T‖₊ * dist (iteratedFDeriv ℝ s f p) (iteratedFDeriv ℝ s f q) :=
      T.lipschitzWith.dist_le_mul _ _
    _ ≤ ‖T‖₊ * (H * dist p q ^ (β : ℝ)) :=
      mul_le_mul_of_nonneg_left (hH.dist_le hp hq) (norm_nonneg _)
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]

set_option maxHeartbeats 600000 in
/-- A second application of the chart gain gives Hölder fourth derivatives
when the coefficient and forcing are C² with Hölder second derivatives. -/
theorem contDiffOn_four_and_holderOnWith_of_elliptic_chart_equation {n d : ℕ}
    {c : Vec (n + 1)} {r lam Λ : ℝ} {β H : ℝ≥0}
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1)
    {u F : Vec (n + 1) → Vec d} {a : Fin (n + 1) → Fin (n + 1) → Vec (n + 1) → ℝ}
    (hu : ContDiffOn ℝ 3 u (ball c (4 * r)))
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) (ball c (4 * r)))
    (hF : ContDiffOn ℝ 2 F (ball c (4 * r)))
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 3 u) (closedBall c (3 * r)))
    (hDa : ∀ i j, ∃ K, HolderOnWith K β (iteratedFDeriv ℝ 2 (a i j)) (closedBall c (3 * r)))
    (hDF : ∃ K, HolderOnWith K β (iteratedFDeriv ℝ 2 F) (closedBall c (3 * r)))
    (heq : ∀ x ∈ ball c (4 * r), ∑ i, ∑ j, a i j x • chartPartial i (chartPartial j u) x = F x)
    (hell : UniformlyEllipticOn (ball c (2 * r)) (fun x => Matrix.of fun i j => a i j x) lam Λ) :
    ContDiffOn ℝ 4 u (ball c (r / 2)) ∧
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 4 u) (ball c (r / 2)) := by
  let U := ball c (4 * r)
  let K := closedBall c (3 * r)
  let V := ball c (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hVU : V ⊆ U := ball_subset_ball (by linarith)
  have ha₁ (i j : Fin (n + 1)) : ContDiffOn ℝ 1 (a i j) U :=
    (ha i j).of_le (by decide)
  have hDa₁ (i j : Fin (n + 1)) :
      ∃ B, HolderOnWith B β (fderiv ℝ (a i j)) K := by
    exact exists_holderOnWith_of_contDiffAt hK (fun p hp =>
      ((ha i j).contDiffAt (isOpen_ball.mem_nhds (hKU hp))).fderiv_right (m := 1) (by decide)) hβ₁.le
  let G (k : Fin (n + 1)) (p : Vec (n + 1)) := chartPartial k F p -
    ∑ i, ∑ j, chartPartial k (a i j) p • chartPartial i (chartPartial j u) p
  have hG (k : Fin (n + 1)) : ContDiffOn ℝ 1 (G k) U :=
    (contDiffOn_chartPartial isOpen_ball hF k).sub (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun j _ => (contDiffOn_chartPartial isOpen_ball (ha i j) k).smul
        (contDiffOn_chartPartial isOpen_ball (contDiffOn_chartPartial isOpen_ball hu j) i))
  have hs : ∀ k : Fin (n + 1), ContDiffOn ℝ 3 (chartPartial k u) V ∧
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ 3 (chartPartial k u)) V := by
    intro k
    have hP (p : Vec (n + 1)) (hp : p ∈ K) : ContDiffAt ℝ 3 u p :=
      hu.contDiffAt (isOpen_ball.mem_nhds (hKU hp))
    -- Currying the Hessian of the first directional derivative preserves the top exponent.
    let L : (Vec (n + 1) →L[ℝ] Vec d) →L[ℝ] Vec d :=
      ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single k 1)
    have hD₂ : HolderOnWith H β (iteratedFDeriv ℝ 2 (fderiv ℝ u)) K :=
      TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp hH
    obtain ⟨B, hHess⟩ := exists_holderOnWith_iteratedFDeriv_linear_postcomp L
      (fun p hp => (hP p hp).fderiv_right (m := 2) (by decide)) hD₂
    exact contDiffOn_three_and_holderOnWith_of_elliptic_chart_equation hr hβ hβ₁
      (contDiffOn_chartPartial isOpen_ball hu k) ha₁ (hG k) hHess hDa₁
      (exists_holderOnWith_fderiv_differentiated_chart_forcing isOpen_ball hK hKU
        hu ha hF hβ hβ₁.le hH hDa hDF k)
      (fun p hp => chartPartial_satisfies_differentiated_chart_equation isOpen_ball
        hu ha₁ heq k p (hKU hp)) hell
  have hC4 : ContDiffOn ℝ 4 u V := by
    apply contDiffOn_succ_of_chartPartial_coordinates isOpen_ball
      ((hu.mono hVU).differentiableOn (by decide)) 3
    intro j k
    let P : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    apply (P.contDiff.comp_contDiffOn (hs k).1).congr
    intro p hp
    have hd := (hu.contDiffAt (isOpen_ball.mem_nhds (hVU hp))).differentiableAt (by decide)
    exact congrArg (fun D : Vec (n + 1) →L[ℝ] ℝ => D (EuclideanSpace.single k 1))
      (P.fderiv_comp_left hd)
  exact ⟨hC4, exists_holderOnWith_iteratedFDeriv_succ_of_chartPartials
    isOpen_ball Subset.rfl hC4 fun k => (hs k).2⟩

end

end Schauder.Analyticity
