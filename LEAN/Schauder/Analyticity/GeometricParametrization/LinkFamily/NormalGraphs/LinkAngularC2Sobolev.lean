import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol
import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevUpper
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-! # The fixed-link angular C² norm and its quantitative Sobolev bound -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Distributions ENNReal SchwartzMap Topology
open private complexChartBump tsupport_complexChartBump complexChartBump_one
  from Schauder.Geometry.Link.Charts.LinkCompactChartCover

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The maximum of the operator norms of the angular derivatives of orders
zero, one and two on a fixed finite cover by compact link chart balls. -/
noncomputable def AnnularChartCover.angularC2Norm (D : AnnularChartCover A) (f : Γ → Vec d) : ℝ≥0∞ :=
  ⨆ i : Fin D.count, ⨆ p ∈ closedBall (D.center i) (D.radius i), ⨆ j : Fin 3,
    ENNReal.ofReal ‖iteratedFDeriv ℝ j.val (fun x => f (A.param (D.index i) x)) p‖

theorem AnnularChartCover.angularC2Norm_le (D : AnnularChartCover A) (f : Γ → Vec d) {B : ℝ}
    (h : ∀ i p, p ∈ closedBall (D.center i) (D.radius i) → ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun x => f (A.param (D.index i) x)) p‖ ≤ B) :
    D.angularC2Norm f ≤ ENNReal.ofReal B :=
  iSup_le fun i => iSup_le fun p => iSup_le fun hp => iSup_le fun j =>
    ENNReal.ofReal_le_ofReal (h i p hp j.val (Nat.le_of_lt_succ j.isLt))

/-- Each individual operator derivative on a chart core is bounded by the angular C² norm. -/
theorem AnnularChartCover.norm_chartJet_le_angularC2Norm (D : AnnularChartCover A)
    (f : Γ → Vec d) (i : Fin D.count) {p : Vec l} (hp : p ∈ closedBall (D.center i) (D.radius i))
    {j : ℕ} (hj : j ≤ 2) :
    ENNReal.ofReal ‖iteratedFDeriv ℝ j (fun x => f (A.param (D.index i) x)) p‖ ≤ D.angularC2Norm f :=
  le_iSup_of_le i (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le (⟨j,Nat.lt_succ_of_le hj⟩ : Fin 3) le_rfl)))

/-- The angular norm controls the ambient value at each point of the covered link. -/
theorem AnnularChartCover.norm_apply_le_angularC2Norm (D : AnnularChartCover A)
    (f : Γ → Vec d) (θ : Γ) : ENNReal.ofReal ‖f θ‖ ≤ D.angularC2Norm f := by
  obtain ⟨i,p,hp,he⟩ := D.covers θ
  subst θ
  refine le_iSup_of_le i (le_iSup_of_le p (le_iSup_of_le (ball_subset_closedBall hp)
    (le_iSup_of_le (0 : Fin 3) ?_)))
  simp only [Fin.val_zero, norm_iteratedFDeriv_zero, le_refl]

private theorem exists_schwartz_angularC2_bound (l d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : 𝓢(Vec l, ComplexVec d), ∀ j ≤ 2, ∀ x,
      ‖iteratedFDeriv ℝ j z x‖ ≤ B * ‖SchwartzMap.toBesselPotentialSpaceCLM ((l+3:ℕ):ℝ) 2 z‖ := by
  have hdim : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (((l+3:ℕ):ℝ) - (2:ℕ)) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith only [(Nat.cast_nonneg l : 0 ≤ (l:ℝ))]
  obtain ⟨B,hB,h⟩ := TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace
    (E := Vec l) (F := ComplexVec d) (k := 2) hdim
  refine ⟨B,hB,fun z j hj x => ?_⟩
  let Z := SchwartzMap.toBesselPotentialSpaceCLM ((l+3:ℕ):ℝ) 2 z
  have he : ((z.toLp 2 : Lp (ComplexVec d) 2 (volume : Measure (Vec l))) : 𝓢'(Vec l, ComplexVec d)) =
      Z.toDistr := by rw [Lp.toTemperedDistribution_toLp_eq, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  have hm := he.symm ▸ Z.memSobolev_toDistr
  have hZ : hm.toBesselPotentialSpace = Z := BesselPotentialSpace.ext
    (hm.toBesselPotentialSpace_toDistr.trans he)
  simpa only [hZ] using h hm z.continuous (z.coeFn_toLp 2 volume) j hj x

/-- For each angular chart ball, a cutoff equal to one on a neighborhood of
the ball gives the Euclidean Sobolev bound for the same section. -/
private theorem exists_angularC2_chart_bound (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (i : Fin D.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothNormalSection A, ∀ p ∈ closedBall (D.center i) (D.radius i),
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun x => (u.val (A.param (D.index i) x)).val) p‖ ≤
        C * ‖smoothLinkSobolev A hsphere (l+3) u‖ := by
  let x := D.center i
  let r := D.radius i
  have hr : 0 < r := (D.good i).1
  let b : ContDiffBump x := ⟨3*r/2,2*r,by positivity,by linarith only [hr]⟩
  let ψ := complexChartBump b
  have hψ : tsupport ψ = closedBall x (2*r) := tsupport_complexChartBump b
  have hcomp : HasCompactSupport ψ := by change IsCompact (tsupport ψ); rw [hψ]; exact isCompact_closedBall _ _
  have hsrc : closedBall x (2*r) ⊆ (A.param (D.index i)).source := (D.good i).2
  obtain ⟨B,hB,hEucl⟩ := exists_schwartz_angularC2_bound l d
  obtain ⟨C,hC,hcut⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le hsphere
    (D.index i) (l+3) (isCompact_closedBall x (2*r)) hsrc ψ hψ.subset
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro u p hp j hj
  obtain ⟨z,hz⟩ := A.exists_schwartz_normalSection_chart_cutoff (D.index i) u ψ hcomp (hψ.subset.trans hsrc)
  let f (w : Vec l) := (u.val (A.param (D.index i) w)).val
  have hf : ContDiffAt ℝ j f p := (u.property (D.index i) j).contDiffAt
    ((A.param (D.index i)).open_source.mem_nhds (hsrc (closedBall_subset_closedBall (by linarith only [hr]) hp)))
  have hnear : (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p] euclideanOfRealLinearIsometry d ∘ f := by
    have hmem : p ∈ ball x (3*r/2) := closedBall_subset_ball (by linarith only [hr]) hp
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    rw [hz y, show ψ y = 1 from complexChartBump_one b (ball_subset_closedBall hy), one_smul]
    rfl
  have habs := hcut u (smoothLinkSobolev A hsphere (l+3) u).val (ae_smoothLinkSobolev A hsphere u) z hz
  change ‖iteratedFDeriv ℝ j f p‖ ≤ _
  rw [← (euclideanOfRealLinearIsometry d).norm_iteratedFDeriv_comp_left hf le_rfl,
    ← (hnear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hEucl z j hj p).trans ((mul_le_mul_of_nonneg_left habs hB).trans_eq (mul_assoc _ _ _).symm)

/-- A single constant on the fixed finite cover bounds the angular C² norm
by the angular Sobolev norm of order `dim Γ + 3`. -/
theorem AnnularChartCover.exists_angularC2Norm_le_smoothLinkSobolev
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothNormalSection A,
      D.angularC2Norm (fun θ => (u.val θ).val) ≤ ENNReal.ofReal (C * ‖smoothLinkSobolev A hsphere (l+3) u‖) := by
  classical
  choose C hC hjet using exists_angularC2_chart_bound hsphere D
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro u
  apply D.angularC2Norm_le
  intro i p hp j hj
  exact (hjet i u p hp j hj).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)) (norm_nonneg _))

/-- A uniform embedding constant depending only on the fixed link and its chart cover. -/
noncomputable def AnnularChartCover.angularC2SobolevConstant
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) : ℝ :=
  (D.exists_angularC2Norm_le_smoothLinkSobolev hsphere).choose

theorem AnnularChartCover.angularC2SobolevConstant_nonneg
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    0 ≤ D.angularC2SobolevConstant hsphere :=
  (D.exists_angularC2Norm_le_smoothLinkSobolev hsphere).choose_spec.1

theorem AnnularChartCover.angularC2Norm_le_sobolev
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    D.angularC2Norm (fun θ => (u.val θ).val) ≤
      ENNReal.ofReal (D.angularC2SobolevConstant hsphere * ‖smoothLinkSobolev A hsphere (l+3) u‖) :=
  (D.exists_angularC2Norm_le_smoothLinkSobolev hsphere).choose_spec.2 u

end Schauder.Analyticity
