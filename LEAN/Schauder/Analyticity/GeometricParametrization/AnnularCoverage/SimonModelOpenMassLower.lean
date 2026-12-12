import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.RegularModelBallPacking
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonDataOriginMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelPatchSupport
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelRegularWeight
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryPackedBallMass

/-! # Uniform lower mass on open model subsets -/

namespace Schauder.Analyticity

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {M : VarifoldMeasure (d + n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- Every fixed open subset of the model unit ball has its model mass as a
uniform lower limit under blow-up about nearby spine points. -/
theorem SimonData.exists_modelOpenSet_mass_lower
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) (hk : 0 < k) (hsphere : ∀ a : Γ, ‖a.val‖ = 1)
    {E : Set (Vec (d + n))} (hE : IsOpen E) (hEUnit : E ⊆ ball 0 1) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ y ∈ ball (0 : Vec n) δ, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      (weight (surfaceVarifold (k + n) (modelCylinder Γ n))).real E - a <
        (weight (blowup (k + n) M ((splitCoords d n).symm (Φ y, y)) ρ)).real E := by
  classical
  let μ := weight (surfaceVarifold (k + n) (modelCylinder Γ n))
  let S := splitCoords d n
  let R := {x : Vec (d + n) | x ∈ regularSet (k + n) (modelCylinder Γ n) ∧ 0 < ‖(S x).1‖}
  let ω := (volume : Measure (Vec (k + n))).real (ball 0 1)
  let _ : IsLocallyFiniteMeasure μ := (modelCylinder_tangent_weight_locallyFinite_and_sphere_zero
    A.compact_link hsphere (hS.modelCylinder_mem_tangents_zero hτ hsphere)).1
  obtain ⟨_, hCarrier, hDensity⟩ := modelCylinder_regularPositiveRadius_carrier
    (n := n) hk A.compact_link hsphere
  let E' := R ∩ E
  have hE' : μ.real E' = μ.real E := congrArg ENNReal.toReal (μ.measure_inter_eq_of_ae hCarrier)
  have hE'Finite : μ E' ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (inter_subset_right.trans hEUnit))
  obtain ⟨t, r, hBall, hDisj, hMass⟩ := exists_finset_disjoint_closedBall_packing_of_areaDensity_one
    (μ := μ) (N := k + n) hE'Finite hE (show E' ⊆ E from inter_subset_right)
    (fun x hx => hDensity x hx.1) (fun _ => 1) (fun _ _ => zero_lt_one) (half_pos ha)
  have hRep (x : Vec (d + n)) (hx : x ∈ R) :
      ∃ (u : ℝ) (θ : Γ) (z : Vec n), 0 < u ∧ x = S.symm (u • θ.val, z) := by
    have hCone : (S x).1 ∈ radialCone Γ := hx.1.1.1
    rcases mem_insert_iff.mp hCone with hZero | ⟨u, θ, hu, he⟩
    · exact (norm_pos_iff.mp hx.2 hZero).elim
    · refine ⟨u, θ, (S x).2, hu, S.injective ?_⟩
      rw [S.apply_symm_apply]
      exact Prod.ext he rfl
  let mass (scale : ℝ) := ∑ x ∈ t, ω * (scale * r x) ^ (k + n)
  have hMassCont : Continuous mass :=
    continuous_finsetSum _ fun x _ => continuous_const.mul ((continuous_id.mul continuous_const).pow _)
  have hTarget : μ.real E - a < mass 1 := by
    have hRest : μ.real E - a / 2 ≤ mass 1 := by
      simpa only [hE', mass, one_mul, ω] using hMass
    linarith
  have hPositive : ∀ᶠ scale : ℝ in 𝓝 1, 0 < scale := Ioi_mem_nhds zero_lt_one
  have hNear : ∀ᶠ scale : ℝ in 𝓝[<] 1,
      (0 < scale ∧ scale < 1) ∧ μ.real E - a < mass scale :=
    ((hPositive.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).and
      ((hMassCont.continuousAt.eventually (Ioi_mem_nhds hTarget)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨scale, ⟨hScale, hScaleOne⟩, hScaleMass⟩ := hNear.exists
  let z (i : t) := i.val
  let s (i : t) := scale * r (z i)
  have hs (i : t) : 0 < s i := mul_pos hScale (hBall (z i) i.property).2.1.1
  have hGap (i : t) : 0 < r (z i) - s i :=
    sub_pos.mpr (by simpa only [s, one_mul] using mul_lt_mul_of_pos_right hScaleOne (hBall (z i) i.property).2.1.1)
  have hSupport (i : t) :
      ∃ δ > 0, ∀ y ∈ ball (0 : Vec n) δ, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        ∃ x ∈ (weight M).support, dist (ρ⁻¹ • (x - S.symm (Φ y, y))) (z i) < r (z i) - s i := by
    obtain ⟨u, θ, v, hu, he⟩ := hRep (z i) (hBall (z i) i.property).1.1
    obtain ⟨δ, hδ, hClose⟩ := hS.exists_support_near_modelPatch hσ hτ hsphere hu θ v (hGap i)
    refine ⟨δ, hδ, fun y hy ρ hρ hρδ => ?_⟩
    obtain ⟨x, hx, hDist⟩ := hClose y hy ρ hρ hρδ
    exact ⟨x, hx, (congrArg (dist (ρ⁻¹ • (x - S.symm (Φ y, y)))) he).trans_lt hDist⟩
  choose δ hδ hClose using hSupport
  have hAll : ∀ᶠ u : ℝ in 𝓝 0, ∀ i, u < δ i := eventually_all.mpr fun i => Iio_mem_nhds (hδ i)
  obtain ⟨c, hc, hcδ⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  have hc' : c / 2 ∈ ball (0 : ℝ) c := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hc).le]
    exact half_lt_self hc
  refine ⟨c / 2, half_pos hc, fun y hy ρ hρ hρc => ?_⟩
  let p := S.symm (Φ y, y)
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  have hBlowFinite : weight (blowup (k + n) M p ρ) (ball 0 1) ≠ ∞ := by
    rw [weight_blowup_ball (k + n) M p 0 1 hρ]
    refine ENNReal.mul_ne_top ?_ measure_ball_lt_top.ne
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ).ne')
  have hBDisj : Pairwise (Disjoint on fun i => ball (z i) (r (z i))) := by
    intro i j hij
    apply (hDisj i.property j.property ?_).mono ball_subset_closedBall ball_subset_closedBall
    exact fun h => hij (Subtype.ext h)
  have hSub (i : t) : ball (z i) (r (z i)) ⊆ E :=
    ball_subset_closedBall.trans ((hBall (z i) i.property).2.2)
  have hLower := hM.sum_packedBallMass_le_real_blowup p hρ z (fun i => r (z i)) s hBDisj
    (ne_top_of_le_ne_top hBlowFinite (measure_mono hEUnit)) hSub hs (fun i => by
      have hCut := hcδ (c / 2) hc' i
      obtain ⟨x, hx, hdist⟩ := hClose i y (ball_subset_ball hCut.le hy) ρ hρ (hρc.trans hCut)
      exact ⟨x, hx, hdist.le⟩)
  have hSum : (∑ i : t, ω * (s i) ^ (k + n)) = mass scale := by
    change (∑ i : t, ω * (scale * r i.val) ^ (k + n)) = ∑ x ∈ t, ω * (scale * r x) ^ (k + n)
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach t (fun x => ω * (scale * r x) ^ (k + n))
  exact hScaleMass.trans_le (hSum ▸ hLower)

end Schauder.Analyticity
