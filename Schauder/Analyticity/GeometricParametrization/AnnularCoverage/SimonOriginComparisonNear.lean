import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonOriginComparisonCore
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusSupportMass
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation

/-! # Uniform proximity to the fixed comparison core -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

open private SimonData.eventually_uniform_controlledParam_of_annularSolid_support from
  Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusSupportMass

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- Every support point in the selected solid, after rescaling by eight
annulus radii, lies uniformly close to the fixed origin comparison core.
Both the spine point and the scale are restricted by one cutoff. -/
theorem SimonData.exists_near_originComparisonCore
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k+n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : ∀ a : Γ, ‖a.val‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y ∈ ball (0 : Vec n) δ, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      let p := (splitCoords d n).symm (Φ y,y)
      ∀ x ∈ (weight M).support,
        simonAmbientToAligned (fderiv ℝ Φ y) (x-p) ∈ annularSolid ρ →
        ∃ z ∈ simonOriginComparisonCore Γ n, dist ((8*ρ)⁻¹ • (x-p)) z < η := by
  let S := splitCoords d n
  let B := max 1 ‖S.symm.toContinuousLinearMap‖
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  let e := min (1/8 : ℝ) (η/B)
  have he : 0 < e := lt_min (by norm_num) (div_pos hη hB)
  have heη : e*B ≤ η := (le_div_iff₀ hB).mp (min_le_right _ _)
  have he₁ : e ≤ η := (le_mul_of_one_le_right he.le hB₁).trans heη
  let D := annularChartCover A
  obtain ⟨rLabel,hrLabel,_,hDirections⟩ := chart.exists_ball_linkDirection_sub_lt D hs he
  obtain ⟨rTilt,hrTilt,hRotations⟩ := Metric.mem_nhds_iff.mp
    (tendsto_spineRotationCLM_zero (d := d) (n := n) (ball_mem_nhds _ he))
  have hPower : Tendsto (fun u : Vec n => C * ε * ‖u‖ ^ σ) (𝓝 0) (𝓝 0) := by
    have hNorm : Tendsto (fun u : Vec n => ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Vec n))).tendsto
    simpa only [mul_zero] using (hNorm.rpow_const_nhds_zero hσ).const_mul (C * ε)
  have hLocal : ∀ᶠ u : Vec n in 𝓝 0,
      u ∈ ball 0 τ ∧ C * ε * ‖u‖ ^ σ < min rLabel rTilt :=
    (show ∀ᶠ u : Vec n in 𝓝 0, u ∈ ball 0 τ from ball_mem_nhds 0 hτ).and
      (hPower.eventually (Iio_mem_nhds (lt_min hrLabel hrTilt)))
  obtain ⟨rY,hrY,hY⟩ := Metric.mem_nhds_iff.mp hLocal
  have hApprox := SimonData.eventually_uniform_controlledParam_of_annularSolid_support
    hS hM hσ hτ hs he (min_le_left _ _)
  obtain ⟨rρ,hrρ,hApproxNear⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hApprox
  refine ⟨min rY rρ, lt_min hrY hrρ, ?_⟩
  intro y hy ρ hρ₀ hρ p x hx hSolid
  let L := fderiv ℝ Φ y
  let v := (chart.height (b y)).val
  have hyLocal : y ∈ ball 0 rY := ball_subset_ball (min_le_left _ _) hy
  have hyτ : y ∈ ball 0 τ := (hY hyLocal).1
  have hy₂ : y ∈ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ]) hyτ
  have hJoint : ‖(fderiv ℝ Φ y,(b y).val)‖ ≤ C * ε * ‖y‖ ^ σ := by
    have h := hS.parameters_holder y hy₂ 0 (mem_ball_self (by positivity : 0 < 2*τ))
    rw [hS.tilt_zero,hS.link_zero,dist_zero_right] at h
    change ‖(fderiv ℝ Φ y,(b y).val) - 0‖ ≤ C * ε * ‖y‖ ^ σ at h
    rwa [sub_zero] at h
  have hLabel : ‖(b y).val‖ < rLabel :=
    ((norm_snd_le _).trans hJoint).trans_lt ((hY hyLocal).2.trans_le (min_le_left _ _))
  have hTilt : ‖L‖ < rTilt :=
    ((norm_fst_le _).trans hJoint).trans_lt ((hY hyLocal).2.trans_le (min_le_right _ _))
  have hRot : ‖spineRotationCLM L - 1‖ < e := by
    have h := hRotations (mem_ball_zero_iff.mpr hTilt)
    change spineRotationCLM L ∈ ball 1 e at h
    simpa only [dist_eq_norm] using mem_ball.mp h
  obtain ⟨⟨r,θ,z⟩,hq,hDist⟩ :=
    hApproxNear ⟨hρ₀,hρ.trans_le (min_le_right _ _)⟩ y hyτ x hx hSolid
  have hrLo : 1/3 < r := hq.1.1
  have hrHi : r < 3 := hq.1.2
  have hz : ‖z‖ < 3 := hq.2
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1/3).trans hrLo
  let Q : Vec d × Vec n := (r • linkDirection v θ,z)
  let P : Vec d × Vec n := (r • θ.val,z)
  let Z := S.symm P
  let Zsmall := (8 : ℝ)⁻¹ • Z
  have hZsplit : S Zsmall = (((8 : ℝ)⁻¹*r) • θ.val,(8 : ℝ)⁻¹ • z) := by
    simp only [Zsmall,Z,P,map_smul,ContinuousLinearEquiv.apply_symm_apply,Prod.smul_mk,smul_smul]
  have hZmodel : Zsmall ∈ modelCylinder Γ n := by
    change S Zsmall ∈ radialCone Γ ×ˢ univ
    rw [hZsplit]
    exact ⟨Or.inr ⟨(8 : ℝ)⁻¹*r,θ,by positivity,rfl⟩,mem_univ _⟩
  have hZradial : ‖(S Zsmall).1‖ = r/8 := by
    rw [hZsplit,norm_smul,Real.norm_of_nonneg (by positivity),hs θ,mul_one]
    ring
  have hZaxial : ‖(S Zsmall).2‖ = ‖z‖/8 := by
    rw [hZsplit,norm_smul,Real.norm_of_nonneg (by norm_num)]
    ring
  have hZcore : Zsmall ∈ simonOriginComparisonCore Γ n := by
    refine ⟨hZmodel, ?_⟩
    change 1/32 ≤ ‖(S Zsmall).1‖ ∧ ‖(S Zsmall).1‖ ≤ 1/2 ∧ ‖(S Zsmall).2‖ ≤ 1/2
    rw [hZradial,hZaxial]
    exact ⟨by linarith only [hrLo],by linarith only [hrHi],by linarith only [hz]⟩
  obtain ⟨i,u,hu,huθ⟩ := D.covers θ
  have huCore : u ∈ closedBall (D.center i) (2 * D.radius i) :=
    closedBall_subset_closedBall (by linarith only [(D.good i).1]) (ball_subset_closedBall hu)
  have hDirection : ‖linkDirection v θ - θ.val‖ < e := by
    have h := (hDirections (b y) hLabel i u huCore).1
    change ‖linkDirection v (A.param (D.index i) u) - (A.param (D.index i) u).val‖ < e at h
    rwa [huθ] at h
  have hQnorm : ‖Q‖ ≤ 3 := by
    have hUnit : ‖linkDirection v θ‖ = 1 := by
      simpa only [mem_sphere,dist_zero_right] using linkDirection_mem_sphere v θ (hs θ)
    change max ‖r • linkDirection v θ‖ ‖z‖ ≤ 3
    rw [norm_smul,Real.norm_of_nonneg hr.le,hUnit,mul_one]
    exact max_le hrHi.le hz.le
  have hQP : ‖Q-P‖ ≤ 3*e := by
    change max ‖r • linkDirection v θ - r • θ.val‖ ‖z-z‖ ≤ 3*e
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,sub_self,norm_zero]
    exact max_le (mul_le_mul hrHi.le hDirection.le (norm_nonneg _) (by norm_num)) (by positivity)
  have hRQ : ‖spineRotation L Q - Q‖ ≤ 3*e := calc
    _ = ‖(spineRotationCLM L - 1) Q‖ := by simp
    _ ≤ ‖spineRotationCLM L - 1‖ * ‖Q‖ := (spineRotationCLM L - 1).le_opNorm Q
    _ ≤ e*3 := mul_le_mul hRot.le hQnorm (norm_nonneg _) he.le
    _ = _ := mul_comm _ _
  have hRP : ‖spineRotation L Q - P‖ ≤ 6*e := by
    have h := dist_triangle (spineRotation L Q) Q P
    simp only [dist_eq_norm] at h
    linarith only [h,hRQ,hQP]
  have hAmbient : dist (simonAlignedToAmbient L Q) Z ≤ 6*η := by
    change ‖S.symm (spineRotation L Q) - S.symm P‖ ≤ 6*η
    rw [← map_sub]
    calc
      _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖spineRotation L Q - P‖ :=
        S.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (6*e) := mul_le_mul (le_max_right _ _) hRP (norm_nonneg _) hB.le
      _ = 6 * (e*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heη (by norm_num)
  let X := ρ⁻¹ • (x-p)
  have hClose : dist X Z < 7*η := calc
    _ ≤ dist X (simonAlignedToAmbient L Q) + dist (simonAlignedToAmbient L Q) Z :=
      dist_triangle _ _ _
    _ < e + 6*η := add_lt_add_of_lt_of_le hDist hAmbient
    _ ≤ _ := by linarith only [he₁]
  refine ⟨Zsmall,hZcore,?_⟩
  have hScale : (8*ρ)⁻¹ • (x-p) = (8 : ℝ)⁻¹ • X := by
    dsimp only [X]
    rw [mul_inv_rev,smul_smul,mul_comm (ρ⁻¹)]
  rw [hScale,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have hClose' : ‖X-Z‖ < 7*η := by simpa only [dist_eq_norm] using hClose
  linarith only [hClose',hη]

end Schauder.Analyticity
