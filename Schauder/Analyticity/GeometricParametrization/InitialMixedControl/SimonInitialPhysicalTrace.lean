import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalSlice
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessAnnularSpineTraceDerivative

/-! # Spine traces and lower-order anchors of the initial physical slice -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private theorem norm_le_of_cylHolder_le_at {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {rMax K : ℝ} {f : Point n → E} (hK : 0 ≤ K)
    (h : cylHolder α rMax f ≤ ENNReal.ofReal K) {p : Point n} (hp : p ∈ cylinder n rMax) :
    ‖f p‖ ≤ K := by
  apply (ENNReal.ofReal_le_ofReal_iff hK).mp
  exact (le_iSup (fun x : cylinder n rMax => ENNReal.ofReal ‖f x.val‖) ⟨p, hp⟩).trans
    ((le_add_of_nonneg_right bot_le : cylSup rMax f ≤ cylHolder α rMax f).trans h)

private theorem norm_le_of_physicalAnnularHolderNorm_le_at {E : Type*} [NormedAddCommGroup E]
    {c p : Point n} {α K : ℝ} {f : Point n → E} (hK : 0 ≤ K)
    (h : physicalAnnularHolderNorm c.2 c.1 α f ≤ ENNReal.ofReal K)
    (hp : p ∈ physicalAnnularBaseBall c) : ‖f p‖ ≤ K := by
  apply (ENNReal.ofReal_le_ofReal_iff hK).mp
  have hsup : ENNReal.ofReal ‖f p‖ ≤ ⨆ x ∈ physicalAnnularBaseBall c, ENNReal.ofReal ‖f x‖ :=
    le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  exact hsup.trans ((le_add_of_nonneg_right bot_le).trans h)

private theorem norm_finZero_tensor_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point n [×0]→L[ℝ] E) (w : Fin 0 → Point n) : ‖T w‖ ≤ ‖T‖ := by
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using T.le_opNorm w

/-- The physical center approaches the spine graph. The value at the center of
each normalized base ball is sufficient to identify the radial trace. -/
theorem SimonPhysicalSlice.center_radial_trace
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {y : Vec n} (hy : y ∈ ball 0 τ) :
    Tendsto (fun r : ℝ => (P.gauge (r, y)).1) (𝓝[Ioo 0 (τ/16)] 0) (𝓝 (Φ y)) := by
  apply tendsto_radialTrace_of_norm_sub_le_mul
  intro r hr
  let c : SimonAnnularCenter n τ := ⟨(r, y), ⟨hr, hy⟩⟩
  let e : Point n := (1, 0)
  obtain ⟨_, _, h⟩ := P.realizes c
  have he : e ∈ ball ((1, 0) : Point n) (1/8) := mem_ball_self (by norm_num)
  have ht := mem_ball_zero_iff.mp (h e he).1
  have hF := (norm_fst_le _).trans_lt ht
  change ‖r⁻¹ • ((P.gauge (spineRescale y r e)).1 - Φ y)‖ < R at hF
  have hscale : spineRescale y r e = (r, y) := by
    simp only [spineRescale, e, mul_one, smul_zero, add_zero]
  rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le), inv_mul_eq_div] at hF
  exact ((div_lt_iff₀ hr.1).mp hF).le.trans_eq (mul_comm R r)

private theorem SimonPhysicalSlice.gauge_differentiableAt_center
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (c : SimonAnnularCenter n τ) : DifferentiableAt ℝ P.gauge c.val := by
  have hball : c.val ∈ physicalAnnularBaseBall c.val :=
    mem_ball_self (div_pos c.property.1.1 (by norm_num))
  have hmem : c.val ∈ ⋃ i : SimonAnnularCenter n τ, physicalAnnularBaseBall i.val :=
    mem_iUnion.mpr ⟨c, hball⟩
  have ho := isOpen_iUnion_physicalAnnularBaseBall (fun i : SimonAnnularCenter n τ => i.val)
  exact (P.gauge_smooth.contDiffAt (ho.mem_nhds hmem)).differentiableAt (by simp)

/-- At every annular center the canonical order-zero tensor is the Sobolev
realization of the actual divided height. -/
private theorem SimonPhysicalSlice.realizes_orderZero
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (c : SimonAnnularCenter n τ) (χ : SmoothNormalSection A)
    (hχ : ∀ θ, (χ.val θ).val = (q c.spine).normal θ) (s : ℕ) :
    RealizesPhysicalAngularJet A hsphere (s+2) 0 P.dividedHeight c.val
      (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight c.val) := by
  have hm : ∀ p ∈ physicalAnnularBaseBall c.val, ∀ θ : Γ,
      ContDiffAt ℝ ∞ (fun x => P.dividedHeight x θ) p := by
    intro p hp θ
    exact (ContinuousMap.evalCLM ℝ θ).contDiff.contDiffAt.comp p
      ((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hp))
  have hball : c.val ∈ physicalAnnularBaseBall c.val :=
    mem_ball_self (div_pos c.property.1.1 (by norm_num))
  have hQ : P.dividedHeight = (fun p => p.1⁻¹ • P.height p) := rfl
  rw [hQ]
  simpa only [Nat.sub_zero] using ((P.angular_estimate c s).canonical χ hχ hm 0 (Nat.zero_le 2)).1 c.val hball

omit [CompactSpace Γ] in
private theorem norm_physicalAngularSobolevJet_zero_le_of_realizes {s t : ℕ} (ht : t ≤ s)
    {f : Point n → C(Γ, Vec d)} {p : Point n}
    (h : RealizesPhysicalAngularJet A hsphere s 0 f p (physicalAngularSobolevJet A hsphere s 0 f p)) :
    ‖physicalAngularSobolevJet A hsphere t 0 f p (fun _ => 0)‖ ≤
      ‖physicalAngularSobolevJet A hsphere s 0 f p‖ := by
  let w : Fin 0 → Point n := fun _ => 0
  obtain ⟨u, hu, he⟩ := h w
  let U : Point n [×0]→L[ℝ] LinkSobolev A t :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ _ (smoothLinkSobolev A hsphere t u)
  have hU : RealizesPhysicalAngularJet A hsphere t 0 f p U := by
    intro e
    have hew : e = w := funext fun i => i.elim0
    subst e
    exact ⟨u, hu, ContinuousMultilinearMap.constOfIsEmpty_apply ..⟩
  rw [← hU.eq_physicalAngularSobolevJet, show U w = smoothLinkSobolev A hsphere t u from
    ContinuousMultilinearMap.constOfIsEmpty_apply .., ← lowerLinkSobolevCLM_smoothLinkSobolev A hsphere ht u,
    ← he]
  have hLower : ‖lowerLinkSobolevCLM A ht (physicalAngularSobolevJet A hsphere s 0 f p w)‖ ≤
      ‖physicalAngularSobolevJet A hsphere s 0 f p w‖ := by
    change ‖restrictLinkJetCLM A ht (physicalAngularSobolevJet A hsphere s 0 f p w).val‖ ≤ _
    exact norm_restrictLinkJetCLM_apply_le A ht _
  exact hLower.trans (norm_finZero_tensor_apply_le _ _)

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
/-- All three absolute anchors gain one factor of the cylinder radius. For
the translation, the tilt controls its spine value relative to the origin and
the radial derivative controls the increment from the spine. -/
theorem SimonPhysicalSlice.scaledAnchorBounds
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {K : ℝ} (hs : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s t : ℕ) (ht : t ≤ s+2)
    {H : ℝ} (hH : 0 ≤ H) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε)) :
    cylSup (τ/16) (fun p => p.1 • physicalAngularSobolevJet A hsphere t 0 P.dividedHeight p (fun _ => 0)) +
      cylSup (τ/16) (Prod.fst ∘ P.gauge) + cylSup (τ/16) (fun p => p.1 • (P.gauge p).2) ≤
      ENNReal.ofReal ((τ/16)*((K + 3*(18*(C+Cs s)+3*H))*ε)) := by
  let D := (18*(C+Cs s)+3*H)*ε
  have hD : 0 ≤ D :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (add_nonneg hC (hCs s))) (mul_nonneg (by norm_num) hH)) hε
  obtain ⟨hqJ, hAJ, hBJ⟩ := P.weightedJetBounds hτ hτ₁ (α := 0)
    (by simpa only [NNReal.coe_zero] using hσ) hσ₁ hε hC hCs s hH hχ hfrozen
  have hρ : 0 ≤ τ/16 := by positivity
  have hKε : 0 ≤ K*ε := (norm_nonneg _).trans (hs.graph_bound 0 (mem_ball_self (by positivity)))
  have hySub {y : Vec n} (hy : y ∈ ball 0 (τ/16)) : y ∈ ball 0 τ :=
    ball_subset_ball (show τ/16 ≤ τ by linarith only [hτ]) hy
  have hheight : cylSup (τ/16)
      (fun p => p.1 • physicalAngularSobolevJet A hsphere t 0 P.dividedHeight p (fun _ => 0)) ≤ ENNReal.ofReal ((τ/16)*D) := by
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
    let c : SimonAnnularCenter n τ := ⟨p.val, ⟨p.property.1, hySub p.property.2⟩⟩
    have hreal := P.realizes_orderZero c (χ c.spine) (hχ c.spine) s
    have hhi := norm_le_of_cylHolder_le_at
      (f := physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight) hD
      (by simpa only [Nat.sub_zero] using hqJ 0 (Nat.zero_le 2)) p.property
    have hlo := (norm_physicalAngularSobolevJet_zero_le_of_realizes ht hreal).trans hhi
    change ‖p.val.1 • physicalAngularSobolevJet A hsphere t 0 P.dividedHeight p.val (fun _ => 0)‖ ≤ (τ/16)*D
    rw [norm_smul, Real.norm_of_nonneg p.property.1.1.le]
    exact mul_le_mul p.property.1.2.le hlo (norm_nonneg _) hρ
  have hlabel : cylSup (τ/16) (fun p => p.1 • (P.gauge p).2) ≤ ENNReal.ofReal ((τ/16)*D) := by
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
    have hval := norm_le_of_cylHolder_le_at hD (hBJ 0 (Nat.zero_le 2)) p.property
    simp only [pow_zero, one_smul, norm_iteratedFDeriv_zero] at hval
    change ‖p.val.1 • (P.gauge p.val).2‖ ≤ (τ/16)*D
    rw [norm_smul, Real.norm_of_nonneg p.property.1.1.le]
    exact mul_le_mul p.property.1.2.le hval (norm_nonneg _) hρ
  have hcenter : cylSup (τ/16) (Prod.fst ∘ P.gauge) ≤ ENNReal.ofReal ((τ/16)*(K*ε+D)) := by
    refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
    rcases p with ⟨⟨r,y⟩,⟨hr,hy⟩⟩
    have hyτ := hySub hy
    have hdiff (u : ℝ) (hu : u ∈ Ioo 0 (τ/16)) :
        DifferentiableAt ℝ (Prod.fst ∘ P.gauge) (u,y) :=
      (P.gauge_differentiableAt_center ⟨(u,y),⟨hu,hyτ⟩⟩).fst
    have hrad (u : ℝ) (hu : u ∈ Ioo 0 (τ/16)) :
        ‖fderiv ℝ (Prod.fst ∘ P.gauge) (u,y) ((1,0) : Point n)‖ ≤ D := by
      have hb := norm_le_of_cylHolder_le_at hD (hAJ 0 (Nat.zero_le 1))
        (p := ((u,y) : Point n)) ⟨hu,hy⟩
      simp only [pow_zero, one_smul] at hb
      change ‖iteratedFDeriv ℝ 1 (Prod.fst ∘ P.gauge) (u,y)‖ ≤ D at hb
      rw [norm_iteratedFDeriv_one] at hb
      have he : ‖((1,0) : Point n)‖ = 1 := by simp [Prod.norm_def]
      exact ((fderiv ℝ (Prod.fst ∘ P.gauge) (u,y)).le_opNorm ((1,0) : Point n)).trans
        (by simpa only [he,mul_one] using hb)
    have hb := norm_translation_le_of_radialTrace hr (P.center_radial_trace hyτ) hdiff hrad
    have hΦy : ‖Φ y‖ ≤ (K*ε)*‖y‖ := by
      have hy' := ball_subset_ball (show τ ≤ 2*τ by linarith only [hτ]) hyτ
      have hΦ := (convex_ball (0 : Vec n) (2*τ)).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hs.graph_c1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
        hs.tilt_bound (mem_ball_self (by positivity)) hy'
      simpa only [hs.graph_zero, sub_zero] using hΦ
    have hΦ : ‖Φ y‖ ≤ (K*ε)*(τ/16) :=
      hΦy.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hKε)
    exact hb.trans ((add_le_add hΦ (mul_le_mul_of_nonneg_left hr.2.le hD)).trans_eq (by ring))
  have htotal := add_le_add (add_le_add hheight hcenter) hlabel
  have hWD : 0 ≤ (τ/16)*D := mul_nonneg hρ hD
  have hWC : 0 ≤ (τ/16)*(K*ε+D) := mul_nonneg hρ (add_nonneg hKε hD)
  rw [← ENNReal.ofReal_add hWD hWC, ← ENNReal.ofReal_add (add_nonneg hWD hWC) hWD] at htotal
  convert htotal using 2
  dsimp only [D]
  ring

/-- The radius-scaled anchor estimate also gives the absolute estimate on
the square cylinder of radius `τ/16 ≤ 1`. -/
theorem SimonPhysicalSlice.anchorBounds
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {K : ℝ} (hs : SimonData chart M Φ b σ τ K ε bounds)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s t : ℕ) (ht : t ≤ s+2)
    {H : ℝ} (hH : 0 ≤ H) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε)) :
    cylSup (τ/16) (fun p => p.1 • physicalAngularSobolevJet A hsphere t 0 P.dividedHeight p (fun _ => 0)) +
      cylSup (τ/16) (Prod.fst ∘ P.gauge) + cylSup (τ/16) (fun p => p.1 • (P.gauge p).2) ≤
      ENNReal.ofReal ((K + 3*(18*(C+Cs s)+3*H))*ε) := by
  refine (P.scaledAnchorBounds hs hτ hτ₁ hσ hσ₁ hε hC hCs s t ht hH hχ hfrozen).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hKε : 0 ≤ K*ε := (norm_nonneg _).trans (hs.graph_bound 0 (mem_ball_self (by positivity)))
  have hJ : 0 ≤ (18*(C+Cs s)+3*H)*ε :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (add_nonneg hC (hCs s))) (mul_nonneg (by norm_num) hH)) hε
  have hbound : 0 ≤ (K + 3*(18*(C+Cs s)+3*H))*ε := by nlinarith only [hKε,hJ]
  exact mul_le_of_le_one_left hbound (by linarith only [hτ₁])

/-- The radial column of the physical center differential approaches the
frozen center coefficient when the comparison error has positive exponent. -/
theorem SimonPhysicalSlice.centerDerivative_radial_trace
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (y : ball (0 : Vec n) τ) (hσ : 0 < σ) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    Tendsto (fun r : ℝ => fderiv ℝ (Prod.fst ∘ P.gauge) (r, y.val) ((1,0) : Point n))
      (𝓝[Ioo 0 (τ/16)] 0) (𝓝 ((q y).center)) := by
  apply tendsto_radialCenterDerivative_of_annularGaugeBounds
    (a₀ := Φ y.val) (L := fderiv ℝ Φ y.val) (b := (q y).label) (α := 0)
    (mul_nonneg hC hε) hσ
  · intro r hr
    exact (P.gauge_differentiableAt_center ⟨(r,y.val),⟨hr,y.property⟩⟩).fst
  · intro r hr
    exact P.gauge_estimate ⟨(r,y.val),⟨hr,y.property⟩⟩ 0 le_rfl (by norm_num)

/-- The label of the actual solution approaches the same frozen label. -/
theorem SimonPhysicalSlice.label_radial_trace
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (y : ball (0 : Vec n) τ) (hσ : 0 < σ) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    Tendsto (fun r : ℝ => (P.gauge (r,y.val)).2) (𝓝[Ioo 0 (τ/16)] 0) (𝓝 ((q y).label)) := by
  apply tendsto_radialDerivative_of_rpow_error (D := C*ε) hσ
  intro r hr
  let c : SimonAnnularCenter n τ := ⟨(r,y.val),⟨hr,y.property⟩⟩
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hr.1 (by norm_num))
  have hb := (P.gauge_estimate c 0 le_rfl (by norm_num)).2 0 (Nat.zero_le 2)
  have hm : 0 ≤ (C*ε)*r^σ := mul_nonneg (mul_nonneg hC hε) (Real.rpow_nonneg hr.1.le _)
  have h := norm_le_of_physicalAnnularHolderNorm_le_at hm hb hp
  simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero, c, SimonAnnularCenter.spine] using h

/-- The canonical Sobolev value of the divided height approaches the angular
profile selected at the spine point. -/
theorem SimonPhysicalSlice.dividedHeightSobolev_radial_trace
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (y : ball (0 : Vec n) τ) (hσ : 0 < σ) (hε : 0 ≤ ε) (s : ℕ) (hCs : 0 ≤ Cs s)
    (χ : SmoothNormalSection A) (hχ : ∀ θ, (χ.val θ).val = (q y).normal θ) :
    Tendsto (fun r : ℝ => physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight (r,y.val) (fun _ => 0))
      (𝓝[Ioo 0 (τ/16)] 0) (𝓝 (smoothLinkSobolev A hsphere (s+2) χ)) := by
  apply tendsto_radialDerivative_of_rpow_error (D := Cs s*ε) hσ
  intro r hr
  let c : SimonAnnularCenter n τ := ⟨(r,y.val),⟨hr,y.property⟩⟩
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hr.1 (by norm_num))
  have hs : ∀ p ∈ physicalAnnularBaseBall c.val, ∀ θ : Γ,
      ContDiffAt ℝ ∞ (fun x => P.dividedHeight x θ) p := by
    intro p hp θ
    exact (ContinuousMap.evalCLM ℝ θ).contDiff.contDiffAt.comp p
      ((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hp))
  have hm : 0 ≤ (Cs s*ε)*r^σ := mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg hr.1.le _)
  have hb := (((P.angular_estimate c s).canonical χ hχ hs 0 (Nat.zero_le 2)).2 0 le_rfl (by norm_num)).1
  have h := norm_le_of_physicalAnnularHolderNorm_le_at hm hb hp
  have hpoint := (norm_finZero_tensor_apply_le _ (fun _ => (0 : Point n))).trans h
  have hQ : P.dividedHeight = (fun p => p.1⁻¹ • P.height p) := rfl
  rw [hQ]
  simpa only [Nat.sub_zero, frozenAngularSobolevJet,
    sub_apply, ContinuousMultilinearMap.constOfIsEmpty_apply, c] using hpoint

end Schauder.Analyticity
