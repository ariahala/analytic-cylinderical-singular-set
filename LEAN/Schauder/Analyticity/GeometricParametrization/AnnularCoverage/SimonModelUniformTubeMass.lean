import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonDataOriginMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.UniformBallMassFromComplements

/-! # Uniform upper mass on model tubes from complementary lower bounds -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- Lower bounds on open parts of the model unit ball, together with the
origin mass bound, give uniform near-unit upper mass on every compact
regular model tube inside that ball. -/
theorem SimonData.exists_uniform_tube_mass_lt_of_open_lower
    (h : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k+n) M)
    (hτ : 0 < τ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    {K : Set (Vec (d+n))} (hK : IsCompact K) (hKball : K ⊆ ball 0 1)
    (hDensity : ∀ z ∈ K,
      HasAreaDensity (k+n) (weight (surfaceVarifold (k+n) (modelCylinder Γ n))) z 1)
    (hLower :
      let μ := weight (surfaceVarifold (k+n) (modelCylinder Γ n))
      ∀ E, IsOpen E → E ⊆ ball 0 1 → ∀ a > 0, ∃ r > 0,
        ∀ y ∈ ball (0 : Vec n) r, ∀ ρ ∈ Ioo (0 : ℝ) r,
          μ.real E - a < (weight (blowup (k+n) M ((splitCoords d n).symm (Φ y,y)) ρ)).real E)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ t₀ r₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ 0 < r₀ ∧
      ∀ y ∈ ball (0 : Vec n) r₀, ∀ ρ ∈ Ioo (0 : ℝ) r₀,
        ∀ z ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
          (weight (blowup (k+n) M ((splitCoords d n).symm (Φ y,y)) ρ)).real (ball z t) <
            (1+η)*(volume : Measure (Vec (k+n))).real (ball 0 1)*t^(k+n) := by
  let μ := weight (surfaceVarifold (k+n) (modelCylinder Γ n))
  have hTan := h.modelCylinder_mem_tangents_zero hτ hs
  obtain ⟨hμ,_⟩ := modelCylinder_tangent_weight_locallyFinite_and_sphere_zero A.compact_link hs hTan
  let _ : IsLocallyFiniteMeasure μ := hμ
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let I := Vec n × Ioi (0 : ℝ)
  let f (i : I) := max ‖i.1‖ i.2.val
  let ℒ := Filter.comap f (𝓝 (0 : ℝ))
  let p (y : Vec n) := (splitCoords d n).symm (Φ y,y)
  let ν (i : I) := weight (blowup (k+n) M (p i.1) i.2.val)
  have hSmall {a : ℝ} (ha : 0 < a) : ∀ᶠ i : I in ℒ, i.1 ∈ ball 0 a ∧ i.2.val < a := by
    change {i : I | i.1 ∈ ball 0 a ∧ i.2.val < a} ∈ Filter.comap f (𝓝 (0 : ℝ))
    apply Filter.mem_comap.mpr
    refine ⟨Iio a,Iio_mem_nhds ha,?_⟩
    intro i hi
    have hmax : max ‖i.1‖ i.2.val < a := hi
    exact ⟨mem_ball_zero_iff.mpr ((max_lt_iff.mp hmax).1),(max_lt_iff.mp hmax).2⟩
  have hPzero : p 0 = 0 := by simp [p,h.graph_zero]
  have hΦ : ContinuousAt Φ (0 : Vec n) := h.graph_c1.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self (show 0 < 2*τ by positivity)))
  have hP : ContinuousAt p 0 :=
    (splitCoords d n).symm.continuous.continuousAt.comp (hΦ.prodMk continuousAt_id)
  have hFin (i : I) : ν i (ball 0 1) ≠ ⊤ := by
    dsimp only [ν]
    rw [weight_blowup_ball_zero _ _ _ _ i.2.property, mul_one]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr i.2.property).ne')) measure_ball_lt_top.ne
  have hMono (i : I) (z : Vec (d+n)) :
      MonotoneOn (fun s : ℝ => s ^ (-((k+n : ℕ) : ℤ)) * (ν i).real (ball z s)) (Ioi 0) :=
    hM.monotoneOn_normalizedBallMass_blowup (p i.1) z i.2.property
  have hTotal (a : ℝ) (ha : 0 < a) : ∀ᶠ i in ℒ, (ν i).real (ball 0 1) < μ.real (ball 0 1) + a := by
    let Q (s : ℝ) := (1+s)^(k+n)*(μ.real (ball 0 1)+s)
    have hQ : Continuous Q := by unfold Q; fun_prop
    have hQ₀ : Q 0 < μ.real (ball 0 1)+a := by simpa [Q] using lt_add_of_pos_right (μ.real (ball 0 1)) ha
    have hPos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s,hs₀,hsQ⟩ := (hPos.and
      (hQ.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds hQ₀))).exists
    obtain ⟨R,hR,hMass⟩ := h.exists_uniform_normalizedBallMass_lt_modelCylinder hM hτ hs hs₀.le hs₀
    have hNear : p ⁻¹' ball (0 : Vec (d+n)) (s*R) ∈ 𝓝 (0 : Vec n) :=
      hP (by rw [hPzero]; exact ball_mem_nhds _ (mul_pos hs₀ hR))
    obtain ⟨r₁,hr₁,hrNear⟩ := Metric.mem_nhds_iff.mp hNear
    let r := min R r₁
    have hr : 0 < r := lt_min hR hr₁
    filter_upwards [hSmall hr] with i hi
    have hyR : ‖p i.1‖ ≤ s*R := (mem_ball_zero_iff.mp
      (hrNear ((ball_subset_ball (min_le_right _ _)) hi.1) : p i.1 ∈ ball 0 (s*R))).le
    have hρR : i.2.val ≤ R := hi.2.le.trans (min_le_left _ _)
    have hUpper := hMass (p i.1) hyR i.2.val i.2.property hρR
    rw [show (ν i).real (ball 0 1) = i.2.val ^ (-((k+n : ℕ) : ℤ)) *
        (weight M).real (ball (p i.1) i.2.val) from weight_blowup_real_unitBall _ _ _ i.2.property]
    exact hUpper.trans hsQ
  have hLow (E : Set (Vec (d+n))) (hE : IsOpen E) (hEball : E ⊆ ball 0 1) (a : ℝ) (ha : 0 < a) :
      ∀ᶠ i in ℒ, μ.real E - a < (ν i).real E := by
    obtain ⟨r,hr,hTransfer⟩ := hLower E hE hEball a ha
    filter_upwards [hSmall hr] with i hi
    exact hTransfer i.1 hi.1 i.2.val ⟨i.2.property,hi.2⟩
  obtain ⟨δ,t₀,hδ,ht₀,hEvent⟩ := exists_cthickening_eventually_real_ball_lt_of_complement_lower
    (μ := μ) (ν := ν) (ℱ := ℒ) (N := k+n) hK hKball hDensity hFin hMono hTotal hLow hη
  obtain ⟨O,hO,hSub⟩ := Filter.mem_comap.mp hEvent
  obtain ⟨r₀,hr₀,hR⟩ := Metric.mem_nhds_iff.mp hO
  refine ⟨δ,t₀,r₀,hδ,ht₀,hr₀,?_⟩
  intro y hy ρ hρ
  let i : I := (y,⟨ρ,hρ.1⟩)
  have hi : f i ∈ ball (0 : ℝ) r₀ := by
    apply mem_ball_zero_iff.mpr
    change ‖max ‖y‖ ρ‖ < r₀
    rw [Real.norm_of_nonneg ((norm_nonneg y).trans (le_max_left _ _))]
    exact max_lt_iff.mpr ⟨mem_ball_zero_iff.mp hy,hρ.2⟩
  have hiPre : i ∈ f ⁻¹' O := hR hi
  have hiEvent : ∀ z ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (ν i).real (ball z t) < (1+η)*(volume : Measure (Vec (k+n))).real (ball 0 1)*t^(k+n) :=
    hSub hiPre
  intro z hz t ht htle
  change (ν i).real (ball z t) < (1+η)*(volume : Measure (Vec (k+n))).real (ball 0 1)*t^(k+n)
  exact hiEvent z hz t ht htle

end Schauder.Analyticity
