import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Angular chart bounds imply Lipschitz bounds for the ambient chord distance -/

namespace Schauder.Analyticity

open Set Filter Metric
open scoped Topology NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The inverse link chart is Lipschitz on the image of any compact subchart.
Regularity of its parametrization gives a local lower bound on ambient chords. -/
theorem linkChartInverse_lipschitzOn_compact (A : LinkAtlas l Γ) (i : Fin A.count)
    {S : Set (Vec l)} (hS : IsCompact S) (hsource : S ⊆ (A.param i).source) :
    ∃ K : ℝ≥0, LipschitzOnWith K (A.param i).symm (A.param i '' S) := by
  let e := A.param i
  let f (x : Vec l) := (e x).val
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hS.image_of_continuousOn (e.continuousOn.mono hsource))
  rintro _ ⟨x,hx,rfl⟩
  have hx' := hsource hx
  have hs : HasStrictFDerivAt f (fderiv ℝ f x) x :=
    ((A.smooth_param i 1).contDiffAt (e.open_source.mem_nhds hx')).hasStrictFDerivAt_fderiv one_ne_zero
  have he : Topology.IsInducing (fderiv ℝ f x) :=
    (LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ f x).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (A.regular_param i x hx'))).isEmbedding.isInducing
  obtain ⟨K,hK,hb⟩ := (hs.isTheta_sub he).2.exists_pos
  obtain ⟨U,hU,hxU,hbU⟩ := exists_nhds_square (Asymptotics.isBigOWith_iff.mp hb)
  let T := e.target ∩ e.symm ⁻¹' U
  have hT : T ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx')) ((e.continuousAt_symm (e.map_source hx'))
      (hU.mem_nhds (by rwa [e.left_inv hx'])))
  refine ⟨⟨K,hK.le⟩,T,nhdsWithin_le_nhds hT,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  have h := hbU (mk_mem_prod ha₂ hb₂)
  change ‖e.symm a - e.symm b‖ ≤ K * ‖(e (e.symm a)).val - (e (e.symm b)).val‖ at h
  rw [e.right_inv ha₁,e.right_inv hb₁] at h
  exact h

/-- A single constant compares chart derivative and supremum bounds on the fixed
finite cover to Lipschitz bounds in the ambient chord distance, including
points on different components of the link. -/
theorem AnnularChartCover.exists_chordLipschitzConstant (D : AnnularChartCover A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Γ → E) {B : ℝ}, 0 ≤ B → (∀ θ, ‖f θ‖ ≤ B) →
      (∀ i, DifferentiableOn ℝ (fun x => f (A.param (D.index i) x)) (ball (D.center i) (D.radius i))) →
      (∀ i, ∀ x ∈ ball (D.center i) (D.radius i),
        ‖fderiv ℝ (fun z => f (A.param (D.index i) z)) x‖ ≤ B) →
      ∀ θ ω, dist (f θ) (f ω) ≤ (K*B) * dist θ ω := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let e (i : Fin D.count) := A.param (D.index i)
  let S (i : Fin D.count) := ball (D.center i) (D.radius i)
  let U (i : Fin D.count) := e i '' S i
  have hsource (i) : closedBall (D.center i) (D.radius i) ⊆ (e i).source :=
    (closedBall_subset_closedBall (by linarith only [(D.good i).1] : D.radius i ≤ 2*D.radius i)).trans (D.good i).2
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set Γ)) (c := U) isCompact_univ
    (fun i => (e i).isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (hsource i)))
    (fun θ _ => mem_iUnion.mpr (D.covers θ))
  choose L hL using fun i => linkChartInverse_lipschitzOn_compact A (D.index i) (isCompact_closedBall _ _) (hsource i)
  let K := max 1 (max (∑ i, (L i : ℝ)) (2/δ))
  refine ⟨K,le_max_left _ _,?_⟩
  intro E _ _ f B hB hsup hdiff hder θ ω
  by_cases h : dist ω θ < δ
  · obtain ⟨i,hi⟩ := hLeb θ (mem_univ _)
    obtain ⟨x,hx,ex⟩ := hi (mem_ball_self hδ)
    obtain ⟨y,hy,ey⟩ := hi h
    have hl := (hL i).dist_le_mul (e i x) (mem_image_of_mem _ (ball_subset_closedBall hx))
      (e i y) (mem_image_of_mem _ (ball_subset_closedBall hy))
    change dist ((e i).symm (e i x)) ((e i).symm (e i y)) ≤ (L i : ℝ)*dist (e i x) (e i y) at hl
    rw [(e i).left_inv (hsource _ (ball_subset_closedBall hx)),(e i).left_inv (hsource _ (ball_subset_closedBall hy)),ex,ey] at hl
    have hmean := (convex_ball (D.center i) (D.radius i)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdiff i z hz).differentiableAt (isOpen_ball.mem_nhds hz)) (hder i) hy hx
    rw [← dist_eq_norm,← dist_eq_norm] at hmean
    have hval : dist (f θ) (f ω) ≤ B*dist x y := by simpa only [← ex,← ey,e] using hmean
    have hK : (L i : ℝ) ≤ K :=
      (Finset.single_le_sum (f := fun j => (L j : ℝ)) (fun j _ => (L j).coe_nonneg) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc
      _ ≤ B*((L i : ℝ)*dist θ ω) := hval.trans (mul_le_mul_of_nonneg_left hl hB)
      _ ≤ B*(K*dist θ ω) := by gcongr
      _ = _ := by ring
  · have hd : δ ≤ dist θ ω := by rw [dist_comm]; exact le_of_not_gt h
    have hK : 2/δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 2 ≤ K*dist θ ω := (div_le_iff₀ hδ).mp hK |>.trans
      (mul_le_mul_of_nonneg_left hd (le_trans zero_le_one (le_max_left _ _)))
    calc
      _ ≤ ‖f θ‖ + ‖f ω‖ := dist_le_norm_add_norm _ _
      _ ≤ B+B := add_le_add (hsup θ) (hsup ω)
      _ = 2*B := (two_mul B).symm
      _ ≤ (K*dist θ ω)*B := mul_le_mul_of_nonneg_right h2 hB
      _ = _ := by ring

/-- Uniform conversion factor from the link charts to the Euclidean chord. -/
noncomputable def AnnularChartCover.chordLipschitzConstant (D : AnnularChartCover A) : ℝ :=
  (D.exists_chordLipschitzConstant.{0}).choose

theorem AnnularChartCover.one_le_chordLipschitzConstant (D : AnnularChartCover A) :
    1 ≤ D.chordLipschitzConstant := (D.exists_chordLipschitzConstant.{0}).choose_spec.1

theorem AnnularChartCover.dist_le_chordLipschitzConstant_mul (D : AnnularChartCover A)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Γ → E) {B : ℝ} (hB : 0 ≤ B)
    (hvalue : ∀ θ, ‖f θ‖ ≤ B)
    (hdiff : ∀ i, DifferentiableOn ℝ (fun x => f (A.param (D.index i) x)) (ball (D.center i) (D.radius i)))
    (hslope : ∀ i, ∀ x ∈ ball (D.center i) (D.radius i), ‖fderiv ℝ (fun z => f (A.param (D.index i) z)) x‖ ≤ B)
    (θ ω : Γ) : dist (f θ) (f ω) ≤ (D.chordLipschitzConstant*B)*dist θ ω :=
  (D.exists_chordLipschitzConstant.{0}).choose_spec.2 f hB hvalue hdiff hslope θ ω

end Schauder.Analyticity
