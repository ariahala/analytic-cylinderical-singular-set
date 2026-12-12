import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpHorizontal

/-! # Comparing reconstructed normal heights at different solved trial parameters -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology

open private norm_applyJet_le translated_contDiffAt translated_jet from
  Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionJets
open private norm_graphJet_le from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpPath
open private holder_add from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpHorizontal

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem holder_mono_const {S : Set E} {f : E → Y} {m : ℕ} {γ B C : ℝ}
    (h : HorizontalHolderBound S f m γ B) (hBC : B ≤ C) : HorizontalHolderBound S f m γ C :=
  ⟨fun j hj p hp ↦ (h.1 j hj p hp).trans hBC, fun p hp q hq ↦
    (h.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hBC (by positivity))⟩

private theorem holder_congr_on_open {S : Set E} {f g : E → Y} {m : ℕ} {γ B : ℝ}
    (hS : IsOpen S) (h : EqOn f g S) (hf : HorizontalHolderBound S f m γ B) :
    HorizontalHolderBound S g m γ B := by
  have he (j : ℕ) (p : E) (hp : p ∈ S) : iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p :=
    ((h.eventuallyEq_of_mem (hS.mem_nhds hp)).iteratedFDeriv ℝ j).self_of_nhds
  exact ⟨fun j hj p hp ↦ (he j p hp) ▸ hf.1 j hj p hp, fun p hp q hq ↦ by
    rw [← he m p hp, ← he m q hq]
    exact hf.2 p hp q hq⟩

/-- The finite Hölder norm of a variable linear operator applied to a vector field is
bounded by the product of their finite Hölder norms. -/
theorem HorizontalHolderBound.clm_apply {S : Set E} {A : E → X →L[ℝ] Y} {v : E → X}
    {m : ℕ} {γ M D : ℝ} (hAJ : HorizontalHolderBound S A m γ M)
    (hvJ : HorizontalHolderBound S v m γ D) (hS : Convex ℝ S) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hA : ∀ p ∈ S, ContDiffAt ℝ m A p)
    (hv : ∀ p ∈ S, ContDiffAt ℝ m v p) :
    HorizontalHolderBound S (fun x ↦ A x (v x)) m γ (4 * 2 ^ m * M * D) := by
  refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · apply (norm_applyJet_le hj (hA p hp) (hv p hp) hM (fun i hi ↦ hAJ.1 i hi p hp)
      (fun i hi ↦ hvJ.1 i hi p hp)).trans
    have h : 0 ≤ (2 : ℝ) ^ m * M * D := by positivity
    linarith only [h]
  · let s := dist p q ^ γ
    have hs : 0 ≤ s := Real.rpow_nonneg dist_nonneg _
    let Ap := fun x ↦ A (x + p)
    let Aq := fun x ↦ A (x + q)
    let vp := fun x ↦ v (x + p)
    let vq := fun x ↦ v (x + q)
    let R := fun x ↦ (Ap - Aq) x (vp x)
    let T := fun x ↦ Aq x ((vp - vq) x)
    let F := fun x ↦ A x (v x)
    have hAp : ContDiffAt ℝ m Ap 0 := translated_contDiffAt (hA p hp)
    have hAq : ContDiffAt ℝ m Aq 0 := translated_contDiffAt (hA q hq)
    have hvp : ContDiffAt ℝ m vp 0 := translated_contDiffAt (hv p hp)
    have hvq : ContDiffAt ℝ m vq 0 := translated_contDiffAt (hv q hq)
    have hR : ContDiffAt ℝ m R 0 := (hAp.sub hAq).clm_apply hvp
    have hT : ContDiffAt ℝ m T 0 := hAq.clm_apply (hvp.sub hvq)
    have hRJ : ‖iteratedFDeriv ℝ m R 0‖ ≤ 2 ^ m * (2 * M * s) * D := by
      apply norm_applyJet_le le_rfl (hAp.sub hAq) hvp (by positivity)
      · intro i hi
        change ‖iteratedFDeriv ℝ i (Ap - Aq) 0‖ ≤ _
        rw [iteratedFDeriv_sub_apply (hAp.of_le (Nat.cast_le.mpr hi)) (hAq.of_le (Nat.cast_le.mpr hi))]
        simpa only [Ap, Aq, translated_jet, s] using hAJ.jet_sub_le hS hA hM hγ hγ₁ hi hp hq
      · intro i hi
        simpa only [vp, translated_jet] using hvJ.1 i hi p hp
    have hTJ : ‖iteratedFDeriv ℝ m T 0‖ ≤ 2 ^ m * M * (2 * D * s) := by
      apply norm_applyJet_le le_rfl hAq (hvp.sub hvq) hM
      · intro i hi
        simpa only [Aq, translated_jet] using hAJ.1 i hi q hq
      · intro i hi
        change ‖iteratedFDeriv ℝ i (vp - vq) 0‖ ≤ _
        rw [iteratedFDeriv_sub_apply (hvp.of_le (Nat.cast_le.mpr hi)) (hvq.of_le (Nat.cast_le.mpr hi))]
        simpa only [vp, vq, translated_jet, s] using hvJ.jet_sub_le hS hv hD hγ hγ₁ hi hp hq
    have he : (fun x ↦ F (x + p)) - (fun x ↦ F (x + q)) = R + T := by
      funext x
      change Ap x (vp x) - Aq x (vq x) = (Ap x (vp x) - Aq x (vp x)) + Aq x (vp x - vq x)
      rw [map_sub]
      abel
    have hFp : ContDiffAt ℝ m (fun x ↦ F (x + p)) 0 :=
      translated_contDiffAt ((hA p hp).clm_apply (hv p hp))
    have hFq : ContDiffAt ℝ m (fun x ↦ F (x + q)) 0 :=
      translated_contDiffAt ((hA q hq).clm_apply (hv q hq))
    have hJ := congrArg (fun f : E → Y ↦ iteratedFDeriv ℝ m f 0) he
    change iteratedFDeriv ℝ m ((fun x ↦ F (x + p)) - (fun x ↦ F (x + q))) 0 = _ at hJ
    rw [iteratedFDeriv_sub_apply hFp hFq, translated_jet (f := F) m p, translated_jet (f := F) m q,
      iteratedFDeriv_add_apply hR hT] at hJ
    change ‖iteratedFDeriv ℝ m F p - iteratedFDeriv ℝ m F q‖ ≤ _ * s
    rw [hJ]
    exact (norm_add_le ..).trans ((add_le_add hRJ hTJ).trans_eq (by ring))

/-- Comparing compositions at two moving arguments loses one derivative of the reference
outer function. The two error norms enter linearly, with a uniform constant for all
Hölder exponents between zero and one. -/
theorem exists_compositionDifference_holderBound (m : ℕ) (M D : ℝ)
    (hM : 0 ≤ M) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {U : Set X} {d₀ d₁ : X → Y} {g₀ g₁ : E → X}
      {γ εd εg : ℝ}, IsOpen S → Convex ℝ S → Convex ℝ U →
      MapsTo g₀ S U → MapsTo g₁ S U → 0 ≤ γ → γ ≤ 1 → 0 ≤ εd → 0 ≤ εg →
      (∀ x ∈ U, ContDiffAt ℝ (m + 1 : ℕ) d₀ x) →
      (∀ x ∈ U, ContDiffAt ℝ m (d₁ - d₀) x) →
      (∀ x ∈ S, ContDiffAt ℝ (m + 1 : ℕ) g₀ x) →
      (∀ x ∈ S, ContDiffAt ℝ (m + 1 : ℕ) g₁ x) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j g₁ x‖ ≤ D) →
      HorizontalHolderBound U d₀ (m + 1) γ M →
      HorizontalHolderBound U (d₁ - d₀) m γ εd →
      HorizontalHolderBound S (g₁ - g₀) m γ εg →
      HorizontalHolderBound S (d₁ ∘ g₁ - d₀ ∘ g₀) m γ (C * (εd + εg)) := by
  obtain ⟨C, hC, hc⟩ := exists_composition_holderBound (E := E) (X := X) (Y := Y) m D hD
  obtain ⟨K, hK, hk⟩ := exists_composition_holderBound (E := E) (X := X) (Y := X →L[ℝ] Y) m D hD
  let T := 4 * 2 ^ m * (K * M)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨max C T, hC.trans (le_max_left ..), ?_⟩
  intro S U d₀ d₁ g₀ g₁ γ εd εg hSo hS hU hmap₀ hmap₁ hγ hγ₁ hεd hεg hd₀ hδd hg₀ hg₁
    hg₀J hg₁J hd₀J hδdJ hδgJ
  let g (t : ℝ) (p : E) := (1 - t) • g₀ p + t • g₁ p
  have hmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MapsTo (g t) S U := fun _ hp ↦
    hU (hmap₀ hp) (hmap₁ hp) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hfc (t : ℝ) (p : E) (hp : p ∈ S) : ContDiffAt ℝ (m + 1 : ℕ) (g t) p :=
    ((hg₀ p hp).const_smul (1-t)).add ((hg₁ p hp).const_smul t)
  have hjoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : E) (hp : p ∈ S) :
      ContDiffAt ℝ (m + 1 : ℕ) (fun w : ℝ × E ↦ d₀ (g w.1 w.2)) (t,p) := by
    apply (hd₀ _ (hmap t ht hp)).comp (t,p)
    exact ((contDiffAt_const.sub contDiffAt_fst).smul ((hg₀ p hp).comp (t,p) contDiffAt_snd)).add
      (contDiffAt_fst.smul ((hg₁ p hp).comp (t,p) contDiffAt_snd))
  have hgj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m+1)
      (p : E) (hp : p ∈ S) : ‖iteratedFDeriv ℝ j (g t) p‖ ≤ D := by
    have h₀ := (hg₀ p hp).of_le (Nat.cast_le.mpr hjm)
    have h₁ := (hg₁ p hp).of_le (Nat.cast_le.mpr hjm)
    change ‖iteratedFDeriv ℝ j ((fun y ↦ (1-t) • g₀ y) + fun y ↦ t • g₁ y) p‖ ≤ D
    rw [iteratedFDeriv_add_apply (h₀.const_smul (1-t)) (h₁.const_smul t),
      iteratedFDeriv_const_smul_apply' h₀, iteratedFDeriv_const_smul_apply' h₁]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hg₀J j hj hjm p hp) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hg₁J j hj hjm p hp) ht.1)).trans_eq (by ring)
  have hDF (x : X) (hx : x ∈ U) : ContDiffAt ℝ m (fderiv ℝ d₀) x :=
    (hd₀ x hx).fderiv_right (by simp)
  have hm : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ m)
  have hδg (p : E) (hp : p ∈ S) : ContDiffAt ℝ m (g₁ - g₀) p :=
    ((hg₁ p hp).sub (hg₀ p hp)).of_le hm
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HorizontalHolderBound S (fun p ↦ deriv (fun σ ↦ d₀ (g σ p)) t) m γ (T * εg) := by
    have hA := hk hS hU (hmap t ht) hM hγ hγ₁ hDF (hfc t) (hgj t ht) hd₀J.fderiv
    apply holder_congr_on_open hSo (f := fun p ↦ (fderiv ℝ d₀ (g t p)) ((g₁ - g₀) p)) ?_
      (hA.clm_apply hδgJ hS (mul_nonneg hK hM) hεg hγ hγ₁
        (fun p hp ↦ (hDF _ (hmap t ht hp)).comp p ((hfc t p hp).of_le hm)) hδg)
    intro p hp
    have hlin : HasDerivAt (fun σ ↦ g σ p) ((-1 : ℝ) • g₀ p + (1 : ℝ) • g₁ p) t :=
      (((hasDerivAt_id t).const_sub 1).smul_const (g₀ p)).add ((hasDerivAt_id t).smul_const (g₁ p))
    have ht' : HasDerivAt (fun σ ↦ g σ p) ((g₁ - g₀) p) t := by
      simpa only [Pi.sub_apply, neg_one_smul, one_smul, sub_eq_add_neg, add_comm] using hlin
    exact ((hd₀ _ (hmap t ht hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht' |>.deriv.symm
  have hmotion : HorizontalHolderBound S (d₀ ∘ g₁ - d₀ ∘ g₀) m γ (T * εg) := by
    simpa only [g, sub_self, zero_smul, one_smul, sub_zero, zero_add, add_zero,
      Function.comp_def, Pi.sub_def] using
      horizontalHolderBound_sub_endpoints_of_velocity hjoint hv
  have hfixed := hc hS hU hmap₁ hεd hγ hγ₁ hδd hg₁ hg₁J hδdJ
  have hsum := holder_add (fun p hp ↦ (hδd _ (hmap₁ hp)).comp p ((hg₁ p hp).of_le hm))
    (fun p hp ↦ (((hd₀ _ (hmap₁ hp)).comp p (hg₁ p hp)).sub
      ((hd₀ _ (hmap₀ hp)).comp p (hg₀ p hp))).of_le hm) hfixed hmotion
  have he : (d₁ - d₀) ∘ g₁ + (d₀ ∘ g₁ - d₀ ∘ g₀) = d₁ ∘ g₁ - d₀ ∘ g₀ := by
    funext p
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    abel
  rw [← he, mul_add]
  exact holder_mono_const hsum (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left ..) hεd) (mul_le_mul_of_nonneg_right (le_max_right ..) hεg))

/-- The reconstructed normal height is the chart field evaluated at the solved trial.
An order-`a` change of field at fixed trial and an order-`a` change of the trial graph
together give an order-`a` change of the reconstructed height in the full Hölder norm. -/
theorem exists_gaugeReconstruction_holderBound (m : ℕ) (M D Hdg Hgg : ℝ)
    (hM : 0 ≤ M) (hD : 1 ≤ D) (hHdg : 0 ≤ Hdg) (hHgg : 0 ≤ Hgg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {U : Set (E × X)} {d₀ d₁ : E × X → Y}
      {g₀ g₁ : E → X} {γ a : ℝ}, IsOpen S → Convex ℝ S → Convex ℝ U →
      MapsTo (fun p ↦ (p, g₀ p)) S U → MapsTo (fun p ↦ (p, g₁ p)) S U →
      0 ≤ γ → γ ≤ 1 → 0 ≤ a →
      (∀ x ∈ U, ContDiffAt ℝ (m + 1 : ℕ) d₀ x) →
      (∀ x ∈ U, ContDiffAt ℝ m (d₁ - d₀) x) →
      (∀ x ∈ S, ContDiffAt ℝ (m + 1 : ℕ) g₀ x) →
      (∀ x ∈ S, ContDiffAt ℝ (m + 1 : ℕ) g₁ x) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ S, ‖iteratedFDeriv ℝ j g₁ x‖ ≤ D) →
      HorizontalHolderBound U d₀ (m + 1) γ M →
      HorizontalHolderBound U (d₁ - d₀) m γ (Hdg * a) →
      HorizontalHolderBound S (g₁ - g₀) m γ (Hgg * a) →
      HorizontalHolderBound S (fun p ↦ d₁ (p, g₁ p) - d₀ (p, g₀ p)) m γ (C * a) := by
  obtain ⟨C, hC, hcomp⟩ := exists_compositionDifference_holderBound (E := E)
    (X := E × X) (Y := Y) m M D hM hD
  refine ⟨C * (Hdg + Hgg), by positivity, ?_⟩
  intro S U d₀ d₁ g₀ g₁ γ a hSo hS hU hmap₀ hmap₁ hγ hγ₁ ha hd₀ hδd hg₀ hg₁ hg₀J hg₁J
    hd₀J hδdJ hδgJ
  let G (f : E → X) (p : E) := (p, f p)
  let L := ContinuousLinearMap.inr ℝ E X
  have hchange : G g₁ - G g₀ = L ∘ (g₁ - g₀) := by
    funext p
    exact Prod.ext (sub_self p) rfl
  have hδG : HorizontalHolderBound S (G g₁ - G g₀) m γ (Hgg * a) := by
    rw [hchange]
    exact holder_mono_const (hδgJ.linear_comp (fun p hp ↦
      ((hg₁ p hp).sub (hg₀ p hp)).of_le (Nat.cast_le.mpr (Nat.le_succ m))) L)
      (mul_le_of_le_one_left (mul_nonneg hHgg ha) (ContinuousLinearMap.norm_inr_le_one ..))
  rw [mul_assoc, add_mul]
  exact hcomp hSo hS hU hmap₀ hmap₁ hγ hγ₁ (mul_nonneg hHdg ha) (mul_nonneg hHgg ha)
    hd₀ hδd (fun p hp ↦ contDiffAt_id.prodMk (hg₀ p hp)) (fun p hp ↦ contDiffAt_id.prodMk (hg₁ p hp))
    (fun j hj hjm p hp ↦ (norm_graphJet_le (hg₀ p hp) hj hjm (hg₀J j hj hjm p hp)).trans
      (max_le hD le_rfl))
    (fun j hj hjm p hp ↦ (norm_graphJet_le (hg₁ p hp) hj hjm (hg₁J j hj hjm p hp)).trans
      (max_le hD le_rfl)) hd₀J hδdJ hδG

/-- Precomposing by a linear contraction preserves each finite derivative bound,
including the bound for the zeroth derivative. -/
theorem norm_iteratedFDeriv_comp_linear_contraction_le (L : E →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    {f : X → Y} {j : ℕ} {p : E} (hf : ContDiffAt ℝ j f (L p)) :
    ‖iteratedFDeriv ℝ j (f ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ j f (L p)‖ := by
  rw [iteratedFDeriv_comp_linear_at L f p j hf]
  apply ((iteratedFDeriv ℝ j f (L p)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    pow_le_one₀ (norm_nonneg L) hL (n := j)

/-- A linear contraction preserves the constant in the full finite Hölder bound. -/
theorem HorizontalHolderBound.comp_linear_contraction {U : Set X} {S : Set E} {f : X → Y}
    {m : ℕ} {γ B : ℝ} (h : HorizontalHolderBound U f m γ B) (L : E →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    (hmap : MapsTo L S U) (hf : ∀ p ∈ U, ContDiffAt ℝ m f p) (hγ : 0 ≤ γ) (hB : 0 ≤ B) :
    HorizontalHolderBound S (f ∘ L) m γ B := by
  refine ⟨fun j hj p hp ↦ (norm_iteratedFDeriv_comp_linear_contraction_le L hL
    ((hf _ (hmap hp)).of_le (Nat.cast_le.mpr hj))).trans (h.1 j hj _ (hmap hp)), ?_⟩
  intro p hp q hq
  let J := iteratedFDeriv ℝ m f
  rw [iteratedFDeriv_comp_linear_at L f p m (hf _ (hmap hp)),
    iteratedFDeriv_comp_linear_at L f q m (hf _ (hmap hq))]
  have he : (J (L p)).compContinuousLinearMap (fun _ ↦ L) - (J (L q)).compContinuousLinearMap
      (fun _ ↦ L) = (J (L p) - J (L q)).compContinuousLinearMap (fun _ ↦ L) := by ext; rfl
  rw [he]
  apply ((J (L p) - J (L q)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans
  have hprod : ∏ _ : Fin m, ‖L‖ ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg L) hL (n := m)
  apply (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
  apply (h.2 _ (hmap hp) _ (hmap hq)).trans
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ hγ) hB
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On a link chart the gauge parameters depend only on the base coordinate `e`.
The reconstructed height depends on both `e` and the angle `θ`, so its Hölder norm here
bounds every mixed base and angular derivative through the specified order. -/
theorem exists_gaugeReconstruction_chart_holderBound (m : ℕ) (M D Hdg Hgg : ℝ)
    (hM : 0 ≤ M) (hD : 1 ≤ D) (hHdg : 0 ≤ Hdg) (hHgg : 0 ≤ Hgg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set (E × P)} {V : Set E} {U : Set ((E × P) × X)}
      {d₀ d₁ : (E × P) × X → Y} {g₀ g₁ : E → X} {γ a : ℝ},
      IsOpen S → Convex ℝ S → Convex ℝ U → MapsTo Prod.fst S V →
      MapsTo (fun w : E × P ↦ (w, g₀ w.1)) S U → MapsTo (fun w : E × P ↦ (w, g₁ w.1)) S U →
      0 ≤ γ → γ ≤ 1 → 0 ≤ a →
      (∀ x ∈ U, ContDiffAt ℝ (m + 1 : ℕ) d₀ x) → (∀ x ∈ U, ContDiffAt ℝ m (d₁ - d₀) x) →
      (∀ e ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₀ e) → (∀ e ∈ V, ContDiffAt ℝ (m + 1 : ℕ) g₁ e) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ e ∈ V, ‖iteratedFDeriv ℝ j g₀ e‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ e ∈ V, ‖iteratedFDeriv ℝ j g₁ e‖ ≤ D) →
      HorizontalHolderBound U d₀ (m + 1) γ M → HorizontalHolderBound U (d₁ - d₀) m γ (Hdg * a) →
      HorizontalHolderBound V (g₁ - g₀) m γ (Hgg * a) →
      HorizontalHolderBound S (fun w ↦ d₁ (w, g₁ w.1) - d₀ (w, g₀ w.1)) m γ (C * a) := by
  obtain ⟨C, hC, hrec⟩ := exists_gaugeReconstruction_holderBound (E := E × P) (X := X) (Y := Y)
    m M D Hdg Hgg hM hD hHdg hHgg
  refine ⟨C, hC, ?_⟩
  intro S V U d₀ d₁ g₀ g₁ γ a hSo hS hU hV hmap₀ hmap₁ hγ hγ₁ ha hd₀ hδd hg₀ hg₁ hg₀J hg₁J
    hd₀J hδdJ hδgJ
  let L := ContinuousLinearMap.fst ℝ E P
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E P
  refine hrec (g₀ := g₀ ∘ L) (g₁ := g₁ ∘ L) hSo hS hU hmap₀ hmap₁ hγ hγ₁ ha hd₀ hδd
    (fun w hw ↦ (hg₀ _ (hV hw)).comp w L.contDiff.contDiffAt)
    (fun w hw ↦ (hg₁ _ (hV hw)).comp w L.contDiff.contDiffAt) ?_ ?_ hd₀J hδdJ ?_
  · intro j hj hjm w hw
    exact (norm_iteratedFDeriv_comp_linear_contraction_le L hL
      ((hg₀ _ (hV hw)).of_le (Nat.cast_le.mpr hjm))).trans (hg₀J j hj hjm _ (hV hw))
  · intro j hj hjm w hw
    exact (norm_iteratedFDeriv_comp_linear_contraction_le L hL
      ((hg₁ _ (hV hw)).of_le (Nat.cast_le.mpr hjm))).trans (hg₁J j hj hjm _ (hV hw))
  · exact hδgJ.comp_linear_contraction L hL hV (fun e he ↦ ((hg₁ e he).sub (hg₀ e he)).of_le
      (Nat.cast_le.mpr (Nat.le_succ m))) hγ (mul_nonneg hHgg ha)

end Schauder.Analyticity
