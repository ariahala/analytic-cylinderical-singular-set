import Schauder.Analyticity.ProjectedSystem.HighMode.SimonClassicalAngularAdjoint

/-! # The angular partition formula for a combined height test -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

/-- The angular term tested by a localized normal field is the negative
coordinate divergence paired with the same test. -/
private theorem integral_localizedAngularTest_eq_neg_divergence
    (D : AnnularChartCover A) (i : Fin D.count)
    (F : Fin d → Fin l → Vec l → ℝ)
    (hF : ∀ b a x, x ∈ closedBall (D.center i) (D.radius i) → ContDiffAt ℝ 1 (F b a) x)
    (u : SmoothNormalSection A) :
    let ρ := D.angularAdjointPartition i
    let e := A.param (D.index i)
    let S := ball (D.center i) (D.radius i)
    (∫ x in S, AnnularChartCover.chartAngularTestPairing (D.index i) F (D.localizedAngularTest i u) x) =
      -(∫ x in S, ρ (e x) * ∑ b : Fin d, (u.val (e x)).val b *
        ∑ a : Fin l, fderiv ℝ (F b a) x (EuclideanSpace.single a 1)) := by
  intro ρ e S
  let w := D.localizedAngularTest i u
  let K := closedBall (D.center i) (D.radius i)
  choose φ hφ hφc hφS hφeq using fun b => D.exists_localizedAngularTest_coord i u b
  let dir (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
  let P (b : Fin d) (x : Vec l) := ∑ a : Fin l, fderiv ℝ (φ b) x (dir a) * F b a x
  let G (b : Fin d) (a : Fin l) (x : Vec l) := fderiv ℝ (F b a) x (dir a)
  have hFc (b : Fin d) (a : Fin l) : ContinuousOn (F b a) K := fun x hx =>
    (hF b a x hx).continuousAt.continuousWithinAt
  have hG b a : ContinuousOn (G b a) K := fun x hx =>
    (((hF b a x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  have hi (b : Fin d) : IntegrableOn (P b) S := by
    have hcont : ContinuousOn (P b) K := by
      apply continuousOn_finsetSum
      intro a _
      exact (((hφ b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        (hFc b a)
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let H (b : Fin d) (x : Vec l) := φ b x * ∑ a, G b a x
  have hH b : IntegrableOn (H b) S := by
    have hcont : ContinuousOn (H b) K := (hφ b).continuous.continuousOn.mul
      (continuousOn_finsetSum _ fun a _ => hG b a)
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hPair : (∫ x in S, AnnularChartCover.chartAngularTestPairing (D.index i) F w x) =
      ∑ b, ∫ x in S, P b x := by
    rw [← integral_finsetSum _ (fun b _ => hi b)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, fderiv ℝ (fun y => (w.val (e y)).val b) x (dir a) * F b a x) = P b x
    rw [← (hφeq b x hx).fderiv_eq]
  have hIBP (b : Fin d) : (∫ x in S, P b x) = -(∫ x in S, H b x) := by
    have hLine (a : Fin l) (x : Vec l) (hx : x ∈ S) : HasLineDerivAt ℝ (F b a) (G b a x) x (dir a) :=
      ((hF b a x (ball_subset_closedBall hx)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (dir a)
    have h := integral_smul_sum_lineDeriv_eq_neg_sum_of_tsupport_subset
      (μ := volume) (Ω := S) (s := S) Subset.rfl dir (F b) (G b) (fun x => ∑ a, G b a x)
      (fun a => (hFc b a).mono ball_subset_closedBall) (fun a => (hG b a).mono ball_subset_closedBall) hLine
      (fun _ _ => rfl) ((hφ b).of_le (by simp)) (hφc b) (hφS b)
    change (∫ x in S, H b x) = -(∫ x in S, P b x) at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  rw [hPair]
  simp_rw [hIBP]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun b _ => hH b)]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_ball fun x hx => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h := congrArg (· * ∑ a, G b a x) (hφeq b x hx).self_of_nhds
  change H b x = (ρ (e x) * (u.val (e x)).val b) * ∑ a, G b a x at h
  exact h.trans (mul_assoc _ _ _)

open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
open private AnnularChartCover.continuous_of_core_pullback
  AnnularChartCover.continuousOn_chartAngularTestPairing from Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint

/-- Localize a compatible weak value-plus-angular pairing and integrate by
parts in each open core. The cutoffs in the resulting value tests are
undifferentiated. -/
theorem AnnularChartCover.integral_heightValueAngularPairing_eq_partition
    (D : AnnularChartCover A) (W : SmoothNormalSection A → Γ → ℝ)
    (V : Fin D.count → Vec l → Vec d →L[ℝ] ℝ)
    (F : Fin D.count → Fin d → Fin l → Vec l → ℝ)
    (hV : ∀ i, ContinuousOn (V i) (closedBall (D.center i) (D.radius i)))
    (hF : ∀ i b a x, x ∈ closedBall (D.center i) (D.radius i) → ContDiffAt ℝ 1 (F i b a) x)
    (hW : ∀ u i x, x ∈ ball (D.center i) (D.radius i) →
      Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * W u (A.param (D.index i) x) =
        V i x (u.val (A.param (D.index i) x)).val +
          AnnularChartCover.chartAngularTestPairing (D.index i) (F i) u x)
    (u : SmoothNormalSection A) :
    let R (i : Fin D.count) (x : Vec l) :=
      D.angularAdjointPartition i (A.param (D.index i) x) *
          (V i x (u.val (A.param (D.index i) x)).val -
            ∑ b : Fin d, (u.val (A.param (D.index i) x)).val b *
              ∑ a : Fin l, fderiv ℝ (F i b a) x (EuclideanSpace.single a 1))
    ((∫ θ, W u θ ∂A.riemannianVolume) = ∑ i,
      ∫ x in ball (D.center i) (D.radius i), R i x) ∧
    ∀ i, IntegrableOn (R i) (ball (D.center i) (D.radius i)) := by
  intro R
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let e (i : Fin D.count) := A.param (D.index i)
  let S (i : Fin D.count) := ball (D.center i) (D.radius i)
  let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (e i) x).det
  let w (i : Fin D.count) := D.localizedAngularTest i u
  have hSrc (i : Fin D.count) : S i ⊆ (e i).source :=
    ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D i)
  have hμ (i : Fin D.count) (x : Vec l) (hx : x ∈ S i) : μ i x ≠ 0 :=
    (Real.sqrt_pos.mpr (A.posDef_chartMetric (hSrc i hx)).det_pos).ne'
  have hcontV (u : SmoothNormalSection A) (i : Fin D.count) :
      ContinuousOn (fun x => V i x (u.val (e i x)).val) (closedBall (D.center i) (D.radius i)) :=
    (hV i).clm_apply ((u.property (D.index i) 0).continuousOn.mono (closedBall_subset_simonAngularSource D i))
  have hFc (i : Fin D.count) (b : Fin d) (a : Fin l) :
      ContinuousOn (F i b a) (closedBall (D.center i) (D.radius i)) := fun x hx =>
    (hF i b a x hx).continuousAt.continuousWithinAt
  let g (i : Fin D.count) (x : Vec l) := ∑ b : Fin d, (u.val (e i x)).val b *
    ∑ a : Fin l, fderiv ℝ (F i b a) x (EuclideanSpace.single a 1)
  have hg (i : Fin D.count) : ContinuousOn (g i) (closedBall (D.center i) (D.radius i)) := by
    have hL := closedBall_subset_simonAngularSource D i
    exact continuousOn_finsetSum _ fun b _ =>
      ((EuclideanSpace.proj b).continuous.comp_continuousOn (((u.property (D.index i) 0).continuousOn).mono hL)).mul
      (continuousOn_finsetSum _ fun a _ x hx =>
        (((hF i b a x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt)
  have hρ (i : Fin D.count) : ContinuousOn (fun x => D.angularAdjointPartition i (e i x))
      (closedBall (D.center i) (D.radius i)) := by
    let _ := A.chartedSpace
    exact (D.angularAdjointPartition i).property.continuous.comp_continuousOn
      ((e i).continuousOn.mono (closedBall_subset_simonAngularSource D i))
  have hInt (i : Fin D.count) : IntegrableOn (R i) (S i) :=
    (((hρ i).mul ((hcontV u i).sub (hg i))).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  refine ⟨?_, hInt⟩
  have hcont (w : SmoothNormalSection A) : Continuous (W w) := by
    apply AnnularChartCover.continuous_of_core_pullback D
    intro j
    have hAng := AnnularChartCover.continuousOn_chartAngularTestPairing D j (F j)
      (fun b a => (hFc j b a).mono ball_subset_closedBall) w
    apply ((((hcontV w j).mono ball_subset_closedBall).add hAng).div
      ((A.continuousOn_chartDensity _).mono (hSrc j)) (hμ j)).congr
    intro x hx
    exact (eq_div_iff (hμ j x hx)).mpr ((mul_comm _ _).trans (hW w j x hx))
  have hsum (θ : Γ) : W u θ = ∑ j, W (w j) θ := by
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    apply mul_left_cancel₀ (hμ i x hx)
    change μ i x * W u (e i x) = μ i x * ∑ j, W (w j) (e i x)
    have hValue : ∑ j, V i x ((w j).val (e i x)).val = V i x (u.val (e i x)).val := by
      exact (map_sum (V i x) _ _).symm.trans
        (congrArg (V i x) (D.sum_localizedAngularTest u (e i x)))
    let C (u : SmoothNormalSection A) := AnnularChartCover.chartAngularTestPairing (D.index i) (F i) u x
    have hAng : ∑ j, C (w j) = C u := D.sum_localized_chartAngularTestPairing _ _ u (hSrc i hx)
    calc
      _ = V i x (u.val (e i x)).val + C u := hW u i x hx
      _ = (∑ j, V i x ((w j).val (e i x)).val) + (∑ j, C (w j)) := congrArg₂ (· + ·) hValue.symm hAng.symm
      _ = ∑ j, (V i x ((w j).val (e i x)).val + C (w j)) := Finset.sum_add_distrib.symm
      _ = ∑ j, μ i x * W (w j) (e i x) := Finset.sum_congr rfl fun j _ => (hW (w j) i x hx).symm
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hz (j : Fin D.count) (θ : Γ) (hθ : θ ∉ e j '' S j) : W (w j) θ = 0 := by
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    have hx' := hSrc i hx
    have hρ : (fun θ => D.angularAdjointPartition j θ) =ᶠ[𝓝 (e i x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hθ (D.angularAdjointPartition_subordinate j h))
    have hcomp := hρ.comp_tendsto ((e i).continuousOn.continuousAt ((e i).open_source.mem_nhds hx'))
    have h0 : (fun y => ((w j).val (e i y)).val) =ᶠ[𝓝 x] fun _ => (0 : Vec d) := by
      filter_upwards [hcomp] with y hy
      exact (congrArg (· • (u.val (e i y)).val) hy).trans (zero_smul _ _)
    have hd (b : Fin d) : fderiv ℝ (fun y => ((w j).val (e i y)).val b) x = 0 :=
      (h0.fun_comp (fun z => z b)).fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have hVal : V i x ((w j).val (e i x)).val = 0 :=
      (congrArg (V i x) h0.self_of_nhds).trans (map_zero _)
    have hAng : AnnularChartCover.chartAngularTestPairing (D.index i) (F i) (w j) x = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      exact (congrArg (fun L : Vec l →L[ℝ] ℝ => L (EuclideanSpace.single a 1) * F i b a x)
        (hd b)).trans (zero_mul _)
    have h := (hW (w j) i x hx).trans ((congrArg₂ (· + ·) hVal hAng).trans (zero_add _))
    exact (mul_eq_zero.mp h).resolve_left (hμ i x hx)
  rw [integral_congr_ae (Eventually.of_forall hsum), integral_finsetSum _ (fun j _ =>
    (hcont (w j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz i),
    A.setIntegral_riemannianVolume_param_image measurableSet_ball (hSrc i)]
  rw [setIntegral_congr_fun measurableSet_ball (hW (w i) i)]
  let A₁ (x : Vec l) := V i x ((w i).val (e i x)).val
  let A₂ := AnnularChartCover.chartAngularTestPairing (D.index i) (F i) (w i)
  let B (x : Vec l) := D.angularAdjointPartition i (e i x) * g i x
  let L := closedBall (D.center i) (D.radius i)
  have hL : L ⊆ (e i).source := closedBall_subset_simonAngularSource D i
  have hi₁ : IntegrableOn A₁ (S i) :=
    ((hcontV (w i) i).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi₂ : IntegrableOn A₂ (S i) := by
    have h : ContinuousOn A₂ L := by
      apply continuousOn_finsetSum
      intro b _
      apply continuousOn_finsetSum
      intro a _
      have hr := ((EuclideanSpace.proj b).contDiff.comp_contDiffOn
        (contDiffOn_infty.mpr ((w i).property (D.index i))))
      exact (((hr.continuousOn_fderiv_of_isOpen (e i).open_source (by simp)).clm_apply
        continuousOn_const).mono hL).mul (hFc i b a)
    exact (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hiB : IntegrableOn B (S i) :=
    (((hρ i).mul (hg i)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change (∫ x in S i, A₁ x + A₂ x) = _
  rw [integral_add hi₁ hi₂, integral_localizedAngularTest_eq_neg_divergence D i (F i) (hF i) u]
  change (∫ x in S i, A₁ x) + -(∫ x in S i, B x) = _
  rw [← sub_eq_add_neg, ← integral_sub hi₁ hiB]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  let r := D.angularAdjointPartition i (e i x)
  let η := (u.val (e i x)).val
  change V i x (r • η) - r * g i x = r * (V i x η - g i x)
  exact (congrArg (· - r * g i x) (map_smul (V i x) r η)).trans (mul_sub _ _ _).symm

open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea

/-- A relative chart coefficient compatible on the closed cores already
has the correct intrinsic representative everywhere on those cores. -/
theorem simonPrecompactAngularFunction_param_of_core_compatible (D : AnnularChartCover A)
    (g : Fin D.count → Vec l → ℝ)
    (hCompatible : ∀ i j x y,
      x ∈ closedBall (D.center i) (D.radius i) → y ∈ closedBall (D.center j) (D.radius j) →
        A.param (D.index i) x = A.param (D.index j) y → g i x = g j y)
    (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
    simonPrecompactAngularFunction D g (A.param (D.index i) x) = g i x := by
  let A' := momentCoverAtlas D
  obtain ⟨j,y,hy,he⟩ := (existsUnique_integrationCell A' (A.param (D.index i) x)).exists
  have he' : A.param (D.index j) y = A.param (D.index i) x := he
  exact ((congrArg (simonPrecompactAngularFunction D g) he').symm.trans
    (simonPrecompactAngularFunction_param D g (i := j) hy)).trans
      (hCompatible j i y x (simonPrecompactAngularCell_subset_closedBall D j hy) hx he')

/-- Integrating a continuous relative density on the link is the sum of
its disjoint cell integrals with chart volume. -/
theorem AnnularChartCover.integral_eq_sum_cells_of_continuous (D : AnnularChartCover A)
    (f : Γ → ℝ) (hf : Continuous f) :
    (∫ θ, f θ ∂A.riemannianVolume) = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * f (A.param (D.index i) x) := by
  let e (i : Fin D.count) := A.param (D.index i)
  let G (i : Fin D.count) (x : Vec l) := f (e i x)
  have hG : simonPrecompactAngularFunction D G = f := by
    funext θ
    obtain ⟨i,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
    change e i x = θ at he
    rw [← he]
    exact simonPrecompactAngularFunction_param D G hx
  have hi := integral_simonPrecompactAngularFunction D G (fun i => hf.comp_continuousOn (e i).continuousOn)
  exact (congrArg (fun g : Γ → ℝ => ∫ θ, g θ ∂A.riemannianVolume) hG).symm.trans hi

end
end Schauder.Analyticity
