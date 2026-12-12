import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularPhysicalSobolevJets
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatching

/-! # Global Hölder estimates from annular comparison with frozen fields -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ENNReal NNReal Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The local cylinder norm can use the physical annular norm at the same
scale; including identical points in the latter seminorm is harmless. -/
theorem cylScaledHolderOn_le_physicalAnnularHolderNorm (α : ℝ≥0)
    (F : Point n → E) (c : Point n) (hc : 0 ≤ c.1) :
    cylScaledHolderOn α c.1 (ball c (c.1/8)) F ≤ physicalAnnularHolderNorm c.2 c.1 α F := by
  unfold cylScaledHolderOn cylSupOn physicalAnnularHolderNorm
  apply add_le_add
  · exact iSup_le fun p => le_iSup_of_le p.val (le_iSup_of_le p.property le_rfl)
  · refine iSup_le fun p => iSup_le fun q => iSup_le fun _ => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
    gcongr
    exact le_iSup_of_le p.val (le_iSup_of_le p.property
      (le_iSup_of_le q.val (le_iSup_of_le q.property le_rfl)))

private theorem positiveRadius_far_rpow_le {r D a σ : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D)
    (ha : 1 ≤ a) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hfar : r ≤ a*D) :
    r^σ ≤ a*D^σ := by
  have hpow := Real.rpow_le_rpow hr hfar hσ
  rw [Real.mul_rpow (zero_le_one.trans ha) hD] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le ha hσ₁).trans_eq (Real.rpow_one a))
    (Real.rpow_nonneg hD _))

/-- An annular comparison with a frozen spine field gives a global increment
bound in the manuscript's joint distance. Nearby points use one physical
annulus. For a separated pair, both radii are bounded by nine times the
joint distance and each value can be compared to its own frozen value. -/
theorem norm_and_increment_le_of_physicalAnnularHolderNorm
    {S : Set (Point n)} {Y : Set (Vec n)} {F : Point n → E} {f : Vec n → E}
    {α : ℝ≥0} {σ M B : ℝ} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ Y)
    (hf : ∀ y ∈ Y, ‖f y‖ ≤ B)
    (hfh : ∀ y ∈ Y, ∀ y' ∈ Y, ‖f y-f y'‖ ≤ B * dist y y'^σ)
    (hloc : ∀ c ∈ S, physicalAnnularHolderNorm c.2 c.1 α (fun p => F p-f c.2) ≤
      ENNReal.ofReal (M*c.1^σ)) :
    (∀ p ∈ S, ‖F p‖ ≤ M+B) ∧
    ∀ p ∈ S, ∀ q ∈ S, ‖F p-F q‖ ≤ (17*M+2*B) * jointDist p q^(α : ℝ) := by
  have hσ : 0 ≤ σ := α.coe_nonneg.trans hασ
  have hscaled (c) (hc : c ∈ S) :=
    (cylScaledHolderOn_le_physicalAnnularHolderNorm α (fun p => F p-f c.2) c (hS c hc).1.le).trans
      (hloc c hc)
  have hclose (c) (hc : c ∈ S) : ‖F c-f c.2‖ ≤ M*c.1^σ :=
    norm_le_of_cylScaledHolderOn_le (mul_nonneg hM (Real.rpow_nonneg (hS c hc).1.le _))
      (hscaled c hc) (mem_ball_self (div_pos (hS c hc).1 (by norm_num)))
  have hsize (p) (hp : p ∈ S) : ‖F p‖ ≤ M+B := by
    have hsmall := mul_le_of_le_one_right hM (Real.rpow_le_one (hS p hp).1.le (hS p hp).2.1 hσ)
    calc
      ‖F p‖ = ‖(F p-f p.2)+f p.2‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add ((hclose p hp).trans hsmall) (hf _ (hS p hp).2.2))
  refine ⟨hsize, ?_⟩
  intro p hp q hq
  let D := jointDist p q
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hPow := Real.rpow_nonneg hD (α : ℝ)
  have hpd := hS p hp
  have hqd := hS q hq
  by_cases hnear : q ∈ ball p (p.1/8)
  · have h := norm_sub_le_of_cylScaledHolderOn_le hpd.1
      (mul_nonneg hM (Real.rpow_nonneg hpd.1.le _)) (hscaled p hp)
      (mem_ball_self (div_pos hpd.1 (by norm_num))) hnear
    change ‖(F p-f p.2)-(F q-f p.2)‖ ≤ (M*p.1^σ / p.1^(α : ℝ)) * D^(α : ℝ) at h
    rw [sub_sub_sub_cancel_right, mul_div_assoc, ← Real.rpow_sub hpd.1] at h
    have hr := mul_le_of_le_one_right hM (Real.rpow_le_one hpd.1.le hpd.2.1 (sub_nonneg.mpr hασ))
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hr,hM,hB]) hPow)
  · have hRad : |p.1-q.1| ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    have hTan : dist p.2 q.2 ≤ D := by
      rw [dist_eq_norm]
      exact le_add_of_nonneg_left (abs_nonneg _)
    have hpR : p.1 ≤ 8*D := by
      have hsep := le_of_not_gt (fun h : dist q p < p.1/8 => hnear (mem_ball.mpr h))
      rw [dist_comm, Prod.dist_eq, Real.dist_eq] at hsep
      linarith only [hsep.trans (max_le hRad hTan)]
    have hqR : q.1 ≤ 9*D := by linarith only [(abs_le.mp hRad).1,hpR]
    by_cases hD₁ : D ≤ 1
    · have hpa := positiveRadius_far_rpow_le hpd.1.le hD (by norm_num : (1:ℝ) ≤ 8) hσ hσ₁ hpR
      have hqa := positiveRadius_far_rpow_le hqd.1.le hD (by norm_num : (1:ℝ) ≤ 9) hσ hσ₁ hqR
      have hfD := (hfh _ hpd.2.2 _ hqd.2.2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hTan hσ) hB)
      have htri := dist_triangle4 (F p) (f p.2) (f q.2) (F q)
      rw [dist_comm (f q.2) (F q)] at htri
      simp only [dist_eq_norm] at htri
      have hpD := (hclose p hp).trans (mul_le_mul_of_nonneg_left hpa hM)
      have hqD := (hclose q hq).trans (mul_le_mul_of_nonneg_left hqa hM)
      have hcomp := Real.rpow_le_rpow_of_exponent_ge' hD hD₁ α.coe_nonneg hασ
      calc
        ‖F p-F q‖ ≤ (17*M+B)*D^σ := by linarith only [htri,hpD,hqD,hfD]
        _ ≤ (17*M+2*B)*D^(α : ℝ) := mul_le_mul (by linarith only [hB]) hcomp
          (Real.rpow_nonneg hD _) (by positivity)
    · have hone := Real.one_le_rpow (le_of_not_ge hD₁) α.coe_nonneg
      exact (norm_sub_le ..).trans ((add_le_add (hsize p hp) (hsize q hq)).trans
        (by linarith only [mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 17*M+2*B),hM]))

/-- Supremum plus joint Hölder seminorm of the full field. The constants
multiply the annular and frozen estimates uniformly down to radius zero. -/
theorem cylScaledHolderOn_le_of_physicalAnnularHolderNorm
    {S : Set (Point n)} {Y : Set (Vec n)} {F : Point n → E} {f : Vec n → E}
    {α : ℝ≥0} {σ M B : ℝ} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ Y)
    (hf : ∀ y ∈ Y, ‖f y‖ ≤ B)
    (hfh : ∀ y ∈ Y, ∀ y' ∈ Y, ‖f y-f y'‖ ≤ B * dist y y'^σ)
    (hloc : ∀ c ∈ S, physicalAnnularHolderNorm c.2 c.1 α (fun p => F p-f c.2) ≤
      ENNReal.ofReal (M*c.1^σ)) :
    cylScaledHolderOn α 1 S F ≤ ENNReal.ofReal (18*M+3*B) := by
  obtain ⟨hSup,hInc⟩ := norm_and_increment_le_of_physicalAnnularHolderNorm hασ hσ₁ hM hB hS hf hfh hloc
  have hSum : 18*M+3*B = (M+B)+(17*M+2*B) := by ring
  rw [hSum, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · exact iSup_le fun p : S => ENNReal.ofReal_le_ofReal (hSup p.val p.property)
  · refine iSup_le fun p : S => iSup_le fun q : S => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
    rw [Real.one_rpow, one_mul]
    exact div_le_of_le_mul₀ (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)
      (by positivity) (hInc p.val p.property q.val q.property)

/-- On every smaller square cylinder the conventional mixed Hölder norm
has the same bound. -/
theorem cylHolder_le_of_physicalAnnularHolderNorm
    {R : ℝ} (hR₁ : R ≤ 1) {F : Point n → E} {f : Vec n → E}
    {α : ℝ≥0} {σ M B : ℝ} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ y ∈ ball 0 R, ‖f y‖ ≤ B)
    (hfh : ∀ y ∈ ball 0 R, ∀ y' ∈ ball 0 R, ‖f y-f y'‖ ≤ B * dist y y'^σ)
    (hloc : ∀ c ∈ cylinder n R,
      physicalAnnularHolderNorm c.2 c.1 α (fun p => F p-f c.2) ≤ ENNReal.ofReal (M*c.1^σ)) :
    cylHolder α R F ≤ ENNReal.ofReal (18*M+3*B) := by
  simpa only [cylScaledHolderOn, cylSupOn, cylHolder, cylSup, Real.one_rpow, one_mul] using
    cylScaledHolderOn_le_of_physicalAnnularHolderNorm hασ hσ₁ hM hB
      (fun p (hp : p ∈ cylinder n R) => ⟨hp.1.1,hp.1.2.le.trans hR₁,hp.2⟩) hf hfh hloc

/-- The frozen field is the joint spine trace of the annular field. The
comparison holds along every approach within the physical domain. -/
theorem tendsto_frozen_of_physicalAnnularHolderNorm
    {S : Set (Point n)} {Y : Set (Vec n)} {F : Point n → E} {f : Vec n → E}
    {α : ℝ≥0} {σ M B : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.2 ∈ Y)
    (hfh : ∀ y ∈ Y, ∀ y' ∈ Y, ‖f y-f y'‖ ≤ B * dist y y'^σ)
    (hloc : ∀ c ∈ S, physicalAnnularHolderNorm c.2 c.1 α (fun p => F p-f c.2) ≤
      ENNReal.ofReal (M*c.1^σ)) {y : Vec n} (hy : y ∈ Y) :
    Tendsto F (𝓝[S] ((0,y) : Point n)) (𝓝 (f y)) := by
  have hclose (c) (hc : c ∈ S) : ‖F c-f c.2‖ ≤ M*c.1^σ := by
    apply norm_le_of_cylScaledHolderOn_le (mul_nonneg hM (Real.rpow_nonneg (hS c hc).1.le _))
      ((cylScaledHolderOn_le_physicalAnnularHolderNorm α _ c (hS c hc).1.le).trans (hloc c hc))
      (mem_ball_self (div_pos (hS c hc).1 (by norm_num)))
  have hCont : Continuous (fun p : Point n => M * p.1^σ + B * dist p.2 y^σ) :=
    (continuous_const.mul ((Real.continuous_rpow_const hσ.le).comp continuous_fst)).add
      (continuous_const.mul ((Real.continuous_rpow_const hσ.le).comp (continuous_snd.dist continuous_const)))
  have hLim : Tendsto (fun p : Point n => M*p.1^σ + B*dist p.2 y^σ)
      (𝓝[S] ((0,y) : Point n)) (𝓝 0) := by
    simpa only [dist_self, Real.zero_rpow hσ.ne', mul_zero, add_zero] using
      hCont.continuousAt.continuousWithinAt.tendsto (s := S) (x := ((0,y) : Point n))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hLim
  filter_upwards [self_mem_nhdsWithin] with p hp
  have htri : ‖F p-f y‖ ≤ ‖F p-f p.2‖+‖f p.2-f y‖ := by
    simpa only [dist_eq_norm] using dist_triangle (F p) (f p.2) (f y)
  rw [dist_eq_norm (F p) (f y)]
  exact htri.trans (add_le_add (hclose p hp) (hfh p.2 (hS p hp).2 y hy))

/-- The annuli supplied by Simon give a global estimate over the entire
punctured base with radius less than `τ/16`, and determine its spine trace. -/
theorem initialHolder_and_trace_on_simonBase
    {τ : ℝ} (hτ₁ : τ ≤ 1) {F : Point n → E} {f : Vec n → E}
    {α : ℝ≥0} {σ M B : ℝ} (hσ : 0 < σ) (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ y ∈ ball 0 τ, ‖f y‖ ≤ B)
    (hfh : ∀ y ∈ ball 0 τ, ∀ y' ∈ ball 0 τ, ‖f y-f y'‖ ≤ B * dist y y'^σ)
    (hloc : ∀ y ∈ ball 0 τ, ∀ ρ ∈ Ioo 0 (τ/16),
      physicalAnnularHolderNorm y ρ α (fun p => F p-f y) ≤ ENNReal.ofReal (M*ρ^σ)) :
    let S := Ioo 0 (τ/16) ×ˢ ball (0 : Vec n) τ
    cylScaledHolderOn α 1 S F ≤ ENNReal.ofReal (18*M+3*B) ∧
      ∀ y ∈ ball 0 τ, Tendsto F (𝓝[S] ((0,y) : Point n)) (𝓝 (f y)) := by
  intro S
  have hS (p) (hp : p ∈ S) : 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ ball 0 τ :=
    ⟨hp.1.1, by linarith only [hp.1.2,hτ₁], hp.2⟩
  have hAnn (p) (hp : p ∈ S) := hloc p.2 hp.2 p.1 hp.1
  exact ⟨cylScaledHolderOn_le_of_physicalAnnularHolderNorm hασ hσ₁ hM hB hS hf hfh hAnn,
    fun _ hy => tendsto_frozen_of_physicalAnnularHolderNorm hσ hM
      (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2⟩) hfh hAnn hy⟩

end Schauder.Analyticity
