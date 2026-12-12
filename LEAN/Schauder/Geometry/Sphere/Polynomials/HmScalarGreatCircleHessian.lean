import Schauder.Geometry.Sphere.Jets.HmGreatCircleSecondDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Schauder

open Filter
open scoped InnerProductSpace Topology

noncomputable section

/-- For tangent `v`, the curve below is the great circle with initial
velocity `v`. The formula separates the ambient Hessian and acceleration
terms and is valid also at zero velocity. -/
theorem hmScalarGreatCircle_deriv_deriv
    (θ : hmSphere) (v : Vec 3) {F : Vec 3 → ℝ}
    (hF : ContDiffAt ℝ 2 F θ.val) :
    let c : ℝ → Vec 3 := fun t =>
      Real.cos (‖v‖ * t) • θ.val + (Real.sin (‖v‖ * t) / ‖v‖) • v
    deriv (deriv (fun t => F (c t))) 0 =
      fderiv ℝ (fderiv ℝ F) θ.val v v - ‖v‖ ^ 2 * fderiv ℝ F θ.val θ.val := by
  by_cases hv : v = 0
  · -- At zero velocity the curve is constantly `θ.val`.
    subst v
    simp
  let k : ℝ := ‖v‖
  have hk : 0 < k := norm_pos_iff.mpr hv
  let a : ℝ → ℝ := fun t => Real.cos (k * t)
  let b : ℝ → ℝ := fun t => Real.sin (k * t) / k
  let c : ℝ → Vec 3 := fun t => a t • θ.val + b t • v
  change deriv (deriv (F ∘ c)) 0 =
    fderiv ℝ (fderiv ℝ F) θ.val v v - k ^ 2 * fderiv ℝ F θ.val θ.val
  have harg (t : ℝ) : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have hsin (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.sin (k * s)) (Real.cos (k * t) * k) t := by
    exact (Real.hasDerivAt_sin (k * t)).comp t (harg t)
  have ha (t : ℝ) : HasDerivAt a (-Real.sin (k * t) * k) t := by
    exact (Real.hasDerivAt_cos (k * t)).comp t (harg t)
  have hb (t : ℝ) : HasDerivAt b (a t) t := by
    have hcancel : (Real.cos (k * t) * k) / k = a t := by
      change (Real.cos (k * t) * k) / k = Real.cos (k * t)
      exact (div_eq_iff hk.ne').2 rfl
    simpa only [hcancel] using (hsin t).div_const k
  have ha₀ : HasDerivAt a 0 0 := by simpa using ha 0
  have ha₂ : deriv (deriv a) 0 = -k ^ 2 := by
    by_cases htan : ⟪v, θ.val⟫_ℝ = 0
    · let w : Vec 3 := k⁻¹ • v
      have hw : ‖w‖ = 1 := by
        change ‖k⁻¹ • v‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
        exact inv_mul_cancel₀ hk.ne'
      have hwt : ⟪w, θ.val⟫_ℝ = 0 := by
        simp only [w, real_inner_smul_left, htan, mul_zero]
      let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ θ.val
      have hLθ : L θ.val = 1 := by
        have hθ : ‖θ.val‖ = 1 := by
          have hmem : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
          simpa only [dist_zero_right] using Metric.mem_sphere.mp hmem
        change ⟪θ.val, θ.val⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, hθ, one_pow]
      have hLw : L w = 0 := by
        change ⟪θ.val, w⟫_ℝ = 0
        rw [real_inner_comm, hwt]
      let d : ℝ → ℝ := fun t => 1 + t ^ 2 / 4
      let m : ℝ → ℝ := fun t => 1 - t ^ 2 / 4
      let R : ℝ → ℝ := fun t => m t / d t
      have hd (t : ℝ) : d t ≠ 0 := by
        dsimp [d]
        positivity
      -- The linear probe extracts the radial coefficient of the unit-speed jet.
      have hproj : (L : Vec 3 → ℝ) ∘ (fun t : ℝ =>
          ((1 - t ^ 2 / 4) / (1 + t ^ 2 / 4)) • θ.val +
            (t / (1 + t ^ 2 / 4)) • w) = R := by
        funext t
        change L (R t • θ.val + (t / d t) • w) = R t
        simp only [map_add, map_smul, hLθ, hLw, smul_eq_mul, mul_one, mul_zero, add_zero]
      have hDL : fderiv ℝ (L : Vec 3 → ℝ) = fun _ => L :=
        funext fun x => (L.hasFDerivAt (x := x)).fderiv
      have hR₂ : deriv (deriv R) 0 = -1 := by
        have h := (hmGreatCircle_deriv_deriv θ w hw hwt L L.contDiff).2
        change deriv (deriv ((L : Vec 3 → ℝ) ∘ (fun t : ℝ =>
          ((1 - t ^ 2 / 4) / (1 + t ^ 2 / 4)) • θ.val +
            (t / (1 + t ^ 2 / 4)) • w))) 0 = _ at h
        rw [hproj] at h
        simpa [hDL, hLθ] using h
      have hR_smooth : ContDiff ℝ 2 R := by
        have hm : ContDiff ℝ 2 m := by
          simp only [m, div_eq_mul_inv]
          fun_prop
        have hds : ContDiff ℝ 2 d := by
          simp only [d, div_eq_mul_inv]
          fun_prop
        exact hm.div hds hd
      have hquarter : HasDerivAt (fun t : ℝ => t ^ 2 / 4) 0 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 4
      have hR₀ : HasDerivAt R 0 0 := by
        convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hquarter).div
          ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hquarter) (hd 0) using 1 <;>
          norm_num [R, d, m]
      have hDR₀ : fderiv ℝ R 0 = 0 := by
        rw [hR₀.hasFDerivAt.fderiv]
        ext x
        simp
      -- The rational parameter is twice the tangent of the half-angle;
      -- its derivative at zero is `k`, so its second-jet scaling is `k ^ 2`.
      let e : ℝ → ℝ := fun t => 1 + Real.cos (k * t)
      let u : ℝ → ℝ := fun t => (2 * Real.sin (k * t)) / e t
      have he₀ : e 0 ≠ 0 := by norm_num [e]
      have hu₀ : u 0 = 0 := by simp [u, e]
      have hu₁ : deriv u 0 = k := by
        have he' : HasDerivAt e 0 0 := by
          change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) + a) 0 0
          simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ha₀
        have hsin₀ : HasDerivAt (fun t : ℝ => Real.sin (k * t)) k 0 := by
          simpa only [mul_zero, Real.cos_zero, one_mul] using hsin 0
        convert (((hsin₀.const_mul 2).div he' he₀).deriv) using 1 <;>
          norm_num [e] <;> ring
      have hu_smooth : ContDiffAt ℝ 2 u 0 := by
        apply ContDiffAt.div _ _ he₀
        · fun_prop
        · dsimp [e]
          fun_prop
      have hopen : IsOpen {t : ℝ | e t ≠ 0} := by
        apply isOpen_ne_fun _ continuous_const
        dsimp [e]
        fun_prop
      have hlocal : ∀ t ∈ {t : ℝ | e t ≠ 0}, (R ∘ u) t = a t := by
        intro t ht
        change e t ≠ 0 at ht
        change m (u t) / d (u t) = Real.cos (k * t)
        apply (div_eq_iff (hd (u t))).2
        dsimp [m, d, u, e] at *
        field_simp [ht]
        have hsq := Real.sin_sq_add_cos_sq (k * t)
        have hmul :
            (Real.sin (k * t) ^ 2 + Real.cos (k * t) ^ 2) * Real.cos (k * t) =
              1 * Real.cos (k * t) :=
          congrArg (fun x : ℝ => x * Real.cos (k * t)) hsq
        nlinarith only [hsq, hmul]
      have hlocal' : deriv (R ∘ u) =ᶠ[𝓝 (0 : ℝ)] deriv a := by
        filter_upwards [hopen.mem_nhds (show (0 : ℝ) ∈ {t : ℝ | e t ≠ 0} from he₀)]
          with t ht
        have hmem : ∀ᶠ s in 𝓝 t, s ∈ {s : ℝ | e s ≠ 0} :=
          hopen.mem_nhds ht
        have h : R ∘ u =ᶠ[𝓝 t] a := by
          filter_upwards [hmem] with s hs
          exact hlocal s hs
        exact h.deriv_eq
      have hid₁ : deriv (id : ℝ → ℝ) = fun _ => 1 :=
        funext fun t => (hasDerivAt_id' t).deriv
      have hid₂ : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero, hid₁, deriv_const]
      have hunit : deriv (deriv R) 0 = fderiv ℝ (fderiv ℝ R) 0 1 1 := by
        have h := TauCeti.iteratedDeriv_two_comp hR_smooth.contDiffAt
          (contDiff_id.contDiffAt : ContDiffAt ℝ 2 (id : ℝ → ℝ) 0)
        simpa only [hid₂, hDR₀, hid₁, iteratedDeriv_succ, iteratedDeriv_zero,
          Function.comp_id, id_eq, ContinuousLinearMap.zero_apply, zero_add, add_zero] using h
      have hscale : fderiv ℝ (fderiv ℝ R) 0 k k = k ^ 2 * deriv (deriv R) 0 := by
        calc
          _ = fderiv ℝ (fderiv ℝ R) 0 (k • (1 : ℝ)) (k • (1 : ℝ)) := by
            simp only [smul_eq_mul, mul_one]
          _ = _ := by
            simp only [map_smul, ContinuousLinearMap.smul_apply, ← hunit]
            simp only [smul_eq_mul]
            ring
      have hchain := TauCeti.iteratedDeriv_two_comp hR_smooth.contDiffAt hu_smooth
      have hscaled : deriv (deriv (R ∘ u)) 0 = k ^ 2 * deriv (deriv R) 0 := by
        simpa only [hu₀, hu₁, hDR₀, ContinuousLinearMap.zero_apply, zero_add, add_zero,
          hscale, iteratedDeriv_succ, iteratedDeriv_zero] using hchain
      rw [← hlocal'.deriv_eq, hscaled, hR₂, mul_neg_one]
    · -- The frozen statement also includes non-tangent velocities.
      have ha' : deriv a = fun t => -Real.sin (k * t) * k :=
        funext fun t => (ha t).deriv
      rw [ha']
      convert (((hsin 0).neg).mul_const k).deriv using 1 <;> norm_num <;> ring
  have hb₂ : HasDerivAt (deriv b) 0 0 := by
    rw [show deriv b = a from funext fun t => (hb t).deriv]
    exact ha₀
  have ha'_smooth : DifferentiableAt ℝ (deriv a) 0 := by
    rw [show deriv a = fun t => -Real.sin (k * t) * k from
      funext fun t => (ha t).deriv]
    exact (((hsin 0).neg).mul_const k).differentiableAt
  have hc' : deriv c = fun t => deriv a t • θ.val + deriv b t • v := by
    funext t
    rw [(ha t).deriv, (hb t).deriv]
    exact (((ha t).smul_const θ.val).add ((hb t).smul_const v)).deriv
  have hc₀ : c 0 = θ.val := by simp [c, a, b]
  have hc₁ : deriv c 0 = v := by
    simp only [hc', ha₀.deriv, (hb 0).deriv, a, mul_zero, Real.cos_zero,
      zero_smul, one_smul, zero_add]
  have hc₂ : HasDerivAt (deriv c) (-(k ^ 2) • θ.val) 0 := by
    rw [hc']
    change HasDerivAt ((fun t => deriv a t • θ.val) + (fun t => deriv b t • v))
      (-(k ^ 2) • θ.val) 0
    simpa only [ha₂, zero_smul, add_zero] using
      (ha'_smooth.hasDerivAt.smul_const θ.val).add (hb₂.smul_const v)
  have hc_at (t : ℝ) : HasDerivAt c (deriv c t) t := by
    change HasDerivAt
      ((fun s : ℝ => a s • θ.val) + (fun s : ℝ => b s • v)) (deriv c t) t
    simpa only [hc', (ha t).deriv, (hb t).deriv] using
      ((ha t).smul_const θ.val).add ((hb t).smul_const v)
  have hlocalF : ∃ U ∈ 𝓝 θ.val, ContDiffOn ℝ 2 F U :=
    hF.contDiffOn (le_refl _) (by decide)
  obtain ⟨U, hU, hFU⟩ := hlocalF
  obtain ⟨W, hWU, hW, hθW⟩ := mem_nhds_iff.mp hU
  have hc_near : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ W :=
    (hc_at 0).continuousAt.eventually
      (hW.mem_nhds (show c 0 ∈ W by rwa [hc₀]))
  have hfirst : deriv (F ∘ c) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      fderiv ℝ F (c t) (deriv c t) := by
    filter_upwards [hc_near] with t ht
    have hUt : U ∈ 𝓝 (c t) := mem_of_superset (hW.mem_nhds ht) hWU
    have hFt : DifferentiableAt ℝ F (c t) :=
      ((hFU.differentiableOn (by norm_num)) (c t) (hWU ht)).differentiableAt hUt
    exact (hFt.hasFDerivAt.comp_hasDerivAt t (hc_at t)).deriv
  have hDFsmooth : ContDiffAt ℝ 1 (fderiv ℝ F) θ.val := by
    first
    | exact hF.fderiv_right (by norm_num)
    | exact hF.fderiv (by norm_num)
  have hDFdiff : DifferentiableAt ℝ (fderiv ℝ F) (c 0) := by
    rw [hc₀]
    exact hDFsmooth.differentiableAt (by norm_num)
  have hDF : HasDerivAt (fun t => fderiv ℝ F (c t))
      (fderiv ℝ (fderiv ℝ F) θ.val v) 0 := by
    simpa only [Function.comp_def, hc₀, hc₁] using
      hDFdiff.hasFDerivAt.comp_hasDerivAt 0 (hc_at 0)
  have heval : HasDerivAt (fun t => fderiv ℝ F (c t) (deriv c t))
      (fderiv ℝ (fderiv ℝ F) θ.val v v +
        fderiv ℝ F θ.val (-(k ^ 2) • θ.val)) 0 := by
    simpa only [hc₀, hc₁, add_comm] using hDF.clm_apply hc₂
  rw [hfirst.deriv_eq, heval.deriv]
  simp only [map_smul, smul_eq_mul, neg_mul, sub_eq_add_neg]

end

end Schauder
