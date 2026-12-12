import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonAnnularGraph
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform support near a regular model point -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d + n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- A fixed point of the reference cylinder with positive transverse radius
is approached by support points in blow-ups centered at nearby Simon spine
points. The same threshold works for all sufficiently small scales and spine
centers, by evaluating the selected graph at a translated spine center. -/
theorem SimonData.exists_support_near_modelPatch
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r : ℝ} (hr : 0 < r) (θ : Γ) (z : Vec n)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ ball (0 : Vec n) δ, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ X ∈ (weight M).support,
        dist (ρ⁻¹ • (X - (splitCoords d n).symm (Φ y,y)))
          ((splitCoords d n).symm (r • θ.val,z)) < η := by
  let S := splitCoords d n
  let B := ‖S.symm.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let e := min 1 (η / (8 * B * (1 + r + ‖z‖)))
  have he : 0 < e := lt_min zero_lt_one (div_pos hη (by positivity))
  have heOne : e ≤ 1 := min_le_left _ _
  have heBound : e * (8 * B * (1 + r + ‖z‖)) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let D := annularChartCover A
  obtain ⟨labelR,hLabelR,_,hDirections⟩ := chart.exists_ball_linkDirection_sub_lt D hsphere he
  obtain ⟨tiltR,hTiltR,hRotations⟩ := Metric.mem_nhds_iff.mp
    (tendsto_spineRotationCLM_zero (d := d) (n := n) (ball_mem_nhds _ he))
  let a := min e (min labelR tiltR)
  have ha : 0 < a := lt_min he (lt_min hLabelR hTiltR)
  have hParamPower : Tendsto (fun u : Vec n => C * ε * ‖u‖ ^ σ) (𝓝 0) (𝓝 0) := by
    have hNorm : Tendsto (fun u : Vec n => ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Vec n))).tendsto
    simpa only [mul_zero] using (hNorm.rpow_const_nhds_zero hσ).const_mul (C * ε)
  have hLocalEvent : ∀ᶠ u : Vec n in 𝓝 0, u ∈ ball 0 τ ∧ C * ε * ‖u‖ ^ σ < a :=
    (show ∀ᶠ u : Vec n in 𝓝 0, u ∈ ball 0 τ from ball_mem_nhds 0 hτ).and
      (hParamPower.eventually (Iio_mem_nhds ha))
  obtain ⟨R,hR,hLocal⟩ := Metric.mem_nhds_iff.mp hLocalEvent
  have hSlope (u : Vec n) (hu : u ∈ ball 0 R) : ‖fderiv ℝ Φ u‖ < a := by
    have hu₂ : u ∈ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ]) (hLocal hu).1
    have h := (norm_fst_le ((fderiv ℝ Φ u,(b u).val) - (fderiv ℝ Φ 0,(b 0).val))).trans
      (hS.parameters_holder u hu₂ 0 (mem_ball_self (by positivity : 0 < 2 * τ)))
    simp only [Prod.fst_sub,hS.tilt_zero,sub_zero,dist_zero_right] at h
    exact h.trans_lt (hLocal hu).2
  have hHeightPower : Tendsto (fun t : ℝ => bounds 2 (1/2) * ε * (r*t) ^ σ) (𝓝 0) (𝓝 0) := by
    have hScale : Tendsto (fun t : ℝ => r*t) (𝓝 0) (𝓝 0) := by
      have hId : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [mul_zero] using hId.const_mul r
    simpa only [mul_zero] using (hScale.rpow_const_nhds_zero hσ).const_mul (bounds 2 (1/2) * ε)
  obtain ⟨T,hT,hHeightSmall⟩ := Metric.mem_nhds_iff.mp (hHeightPower.eventually (Iio_mem_nhds he))
  let δ := min (R / (1 + ‖z‖)) (min T ((τ / 16) / r))
  have hδ : 0 < δ := lt_min (div_pos hR (by positivity)) (lt_min hT (div_pos (by positivity) hr))
  refine ⟨δ,hδ,?_⟩
  intro y hy ρ hρ₀ hρδ
  let y' := y + ρ • z
  let scale := r*ρ
  let L' := fderiv ℝ Φ y'
  have hδR : δ * (1 + ‖z‖) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hyR : y ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    have hyδ := mem_ball_zero_iff.mp hy
    nlinarith only [hyδ,hδR,mul_nonneg hδ.le (norm_nonneg z)]
  have hy'R : y' ∈ ball 0 R := by
    have hyδ := mem_ball_zero_iff.mp hy
    have hρz : ‖ρ • z‖ = ρ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hρ₀.le]
    apply mem_ball_zero_iff.mpr
    calc
      ‖y'‖ ≤ ‖y‖ + ‖ρ • z‖ := norm_add_le _ _
      _ < δ + ρ * ‖z‖ := by rw [hρz]; linarith only [hyδ]
      _ ≤ δ * (1 + ‖z‖) := by nlinarith only [mul_le_mul_of_nonneg_right hρδ.le (norm_nonneg z)]
      _ ≤ R := hδR
  have hy'τ : y' ∈ ball 0 τ := (hLocal hy'R).1
  have hScale₀ : 0 < scale := mul_pos hr hρ₀
  have hScaleτ : scale < τ/16 := by
    have hρB := (lt_div_iff₀ hr).mp (hρδ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    simpa [scale,mul_comm] using hρB
  have hρT : ρ ∈ ball 0 T := by
    apply mem_ball_zero_iff.mpr
    rw [Real.norm_of_nonneg hρ₀.le]
    exact hρδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hSmallHeight : bounds 2 (1/2) * ε * scale ^ σ < e := hHeightSmall hρT
  have hSmallRot : ‖spineRotationCLM L' - 1‖ < e := by
    have ht : L' ∈ ball 0 tiltR := mem_ball_zero_iff.mpr
      ((hSlope _ hy'R).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h := hRotations ht
    change spineRotationCLM L' ∈ ball 1 e at h
    simpa only [dist_eq_norm] using mem_ball.mp h
  have hSmallLabel : ‖(b y').val‖ < labelR := by
    have hy'₂ : y' ∈ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ]) hy'τ
    have h := (norm_snd_le ((fderiv ℝ Φ y',(b y').val) - (fderiv ℝ Φ 0,(b 0).val))).trans
      (hS.parameters_holder y' hy'₂ 0 (mem_ball_self (by positivity : 0 < 2 * τ)))
    simp only [Prod.snd_sub,hS.link_zero,sub_zero,dist_zero_right] at h
    exact (h.trans_lt (hLocal hy'R).2).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨raw⟩ := hS.nonempty_annularGraph (c := (scale,y')) hy'τ hScale₀ hScaleτ
  let q : UnitAnnulusPhysicalBase Γ n := (1,θ,0)
  let θ' := linkDirection (chart.height (b y')).val
  obtain ⟨i,u,hu,huθ⟩ := D.covers θ
  have huCore : u ∈ closedBall (D.center i) (2 * D.radius i) :=
    closedBall_subset_closedBall (by linarith only [(D.good i).1]) (ball_subset_closedBall hu)
  have hDirection : ‖θ' θ - θ.val‖ < e := by
    have h := (hDirections (b y') hSmallLabel i u huCore).1
    change ‖θ' (A.param (D.index i) u) - (A.param (D.index i) u).val‖ < e at h
    rwa [huθ] at h
  have hHeight : ‖raw.height q‖ < e := by
    have h := (raw.annulus.chart_bound i (1,u,0) (by norm_num) (by norm_num)
      (ball_subset_closedBall hu) (by norm_num)).1
    change ‖raw.height (1,A.param (D.index i) u,0)‖ ≤ bounds 2 (1/2) * ε * scale ^ σ at h
    rw [huθ] at h
    exact h.trans_lt hSmallHeight
  let U := θ' θ + raw.height q
  let Q : Vec d × Vec n := (U,0)
  let V : Vec d × Vec n := (θ.val,0)
  have hQnorm : ‖Q‖ ≤ 2 := by
    have hUnit : ‖θ' θ‖ = 1 := by
      simpa only [mem_sphere,dist_zero_right] using
        linkDirection_mem_sphere (chart.height (b y')).val θ (hsphere θ)
    have h := norm_add_le (θ' θ) (raw.height q)
    change max ‖U‖ ‖(0 : Vec n)‖ ≤ 2
    rw [norm_zero, max_le_iff]
    refine ⟨?_,by norm_num⟩
    dsimp only [U]
    linarith only [h,hUnit,hHeight,heOne]
  have hQdiff : ‖Q - V‖ ≤ 2*e := by
    change max ‖U - θ.val‖ ‖(0 : Vec n) - 0‖ ≤ 2*e
    rw [sub_self,norm_zero,max_le_iff]
    refine ⟨?_,by positivity⟩
    have heq : U - θ.val = (θ' θ - θ.val) + raw.height q := by dsimp [U]; abel
    rw [heq]
    linarith only [norm_add_le (θ' θ - θ.val) (raw.height q),hDirection,hHeight]
  have hRdiff : ‖spineRotation L' Q - Q‖ ≤ 2*e := by
    calc
      _ = ‖(spineRotationCLM L' - 1) Q‖ := by simp
      _ ≤ ‖spineRotationCLM L' - 1‖ * ‖Q‖ := (spineRotationCLM L' - 1).le_opNorm Q
      _ ≤ 2*e := by
        calc
          _ ≤ e * ‖Q‖ := mul_le_mul_of_nonneg_right hSmallRot.le (norm_nonneg _)
          _ ≤ e * 2 := mul_le_mul_of_nonneg_left hQnorm he.le
          _ = 2*e := mul_comm _ _
  have hFrame : ‖spineRotation L' Q - V‖ ≤ 4*e := by
    have h := dist_triangle (spineRotation L' Q) Q V
    simp only [dist_eq_norm] at h
    linarith only [h,hQdiff,hRdiff]
  have hq : q ∈ raw.domain := raw.annulus.mem_of_unit_bounds (by norm_num) (by norm_num) (by simp)
  obtain ⟨_,⟨X,hX,rfl⟩,hXEq⟩ := raw.annulus.image_subset ⟨q,hq,rfl⟩
  change inverseSpineRotation L' (S X - (Φ y',y')) = scale • rescaledSimonGraph θ' raw.height q at hXEq
  have hQ : rescaledSimonGraph θ' raw.height q = Q := by simp [Q,U,q,rescaledSimonGraph]
  rw [hQ] at hXEq
  have hShift : S X - (Φ y',y') = scale • spineRotation L' Q := by
    rw [← spineRotation_inverseSpineRotation L' (S X - (Φ y',y')),hXEq,
      ← spineRotationCLM_apply,map_smul,spineRotationCLM_apply]
  have hLip : ‖Φ y' - Φ y‖ ≤ e * ‖y' - y‖ := by
    refine (convex_ball (0 : Vec n) R).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := Φ) ?_ ?_ hyR hy'R
    · intro u hu
      have hu₂ : u ∈ ball 0 (2 * τ) := ball_subset_ball (by linarith only [hτ]) (hLocal hu).1
      exact (hS.graph_c1.contDiffAt (isOpen_ball.mem_nhds hu₂)).differentiableAt (by norm_num)
    · exact fun u hu => ((hSlope u hu).trans_le (min_le_left _ _)).le
  have hΔ : y' - y = ρ • z := by dsimp only [y']; abel
  have hScaledDiff : ‖ρ⁻¹ • (Φ y' - Φ y)‖ ≤ e * ‖z‖ := by
    rw [hΔ,norm_smul,Real.norm_of_nonneg hρ₀.le] at hLip
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀.le), ← div_eq_inv_mul, div_le_iff₀ hρ₀]
    linarith only [hLip,show e * (ρ * ‖z‖) = e * ‖z‖ * ρ by ring]
  have hPairDiff : (Φ y',y') - (Φ y,y) = (Φ y' - Φ y,ρ • z) := by
    ext <;> simp [hΔ]
  have hPairScaled : ρ⁻¹ • (S X - (Φ y,y)) =
      (ρ⁻¹ • (Φ y' - Φ y),z) + r • spineRotation L' Q := by
    have hSum : S X - (Φ y,y) = ((Φ y',y') - (Φ y,y)) + scale • spineRotation L' Q := by
      rw [← hShift]
      abel
    have hCoeff : ρ⁻¹ * scale = r := by dsimp only [scale]; field_simp
    rw [hSum,hPairDiff,smul_add,smul_smul,hCoeff]
    simp only [Prod.smul_mk,inv_smul_smul₀ hρ₀.ne']
  refine ⟨X,hX,?_⟩
  let v := ρ⁻¹ • (X - S.symm (Φ y,y)) - S.symm (r • θ.val,z)
  change ‖v‖ < η
  have hV : S v = (ρ⁻¹ • (Φ y' - Φ y),0) + r • (spineRotation L' Q - V) := by
    simp only [v,map_sub,map_smul,ContinuousLinearEquiv.apply_symm_apply]
    rw [hPairScaled]
    have hCenter : (ρ⁻¹ • (Φ y' - Φ y),z) - (r • θ.val,z) =
        (ρ⁻¹ • (Φ y' - Φ y),0) - r • V := by
      ext <;> simp [V]
    calc
      _ = ((ρ⁻¹ • (Φ y' - Φ y),z) - (r • θ.val,z)) + r • spineRotation L' Q := by abel
      _ = _ := by rw [hCenter,smul_sub r (spineRotation L' Q) V]; abel
  have hOp : ‖v‖ ≤ B * ‖S v‖ := calc
    ‖v‖ = ‖S.symm (S v)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S v‖ := S.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ B * ‖S v‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
  have hCoord : ‖S v‖ ≤ e * ‖z‖ + r * (4*e) := by
    rw [hV]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using hScaledDiff
    · rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left hFrame hr.le
  calc
    _ ≤ B * (e * ‖z‖ + r * (4 * e)) := hOp.trans (mul_le_mul_of_nonneg_left hCoord hB.le)
    _ ≤ B * (4 * e * (1 + r + ‖z‖)) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      nlinarith only [he.le,mul_nonneg he.le (norm_nonneg z)]
    _ = e * (8 * B * (1 + r + ‖z‖)) / 2 := by ring
    _ ≤ η / 2 := by linarith only [heBound]
    _ < η := half_lt_self hη

end Schauder.Analyticity
