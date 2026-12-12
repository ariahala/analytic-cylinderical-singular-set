import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity

/-! # Chart agreement of the physical zero-column remainder -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

open private simonTranslationCovariantTrialJet_smul hasDerivAt_heightCovectorRay
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity

set_option cleanup.letToHave false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 2200

/-- The unweighted value-plus-angular height test on an amplitude ray. -/
def simonCovariantHeightTestAmplitude (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (u : SmoothNormalSection A)
    (i : Fin A.count) (x : Vec l) (t : ℝ) : ℝ :=
  fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
    (t • simonTranslationCovariantTrialJet A a b H p i x) (simonCovariantHeightTestJet A u i x)

/-- The unweighted combined covariant height test agrees at overlapping
chart points at every regular amplitude. -/
theorem HasSimonGaugeModelGeometry.covariantHeightTestAmplitude_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (u : SmoothNormalSection A) (t : ℝ) (hbU : t • b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p,y))
    (hregx : 0 < simonPhysicalFieldArea A v (t • a) (t • b) (t • H) p i x)
    (hregy : 0 < simonPhysicalFieldArea A v (t • a) (t • b) (t • H) p j y) :
    simonCovariantHeightTestAmplitude v hk a b H p u i x t =
      simonCovariantHeightTestAmplitude v hk a b H p u j y t := by
  let η := simonJacobiFixedField A u
  let C (i : Fin A.count) (x : Vec l) := simonCovariantHeightTestAmplitude v hk a b H p u i x t
  let Q (i : Fin A.count) (x : Vec l) :=
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A (t • a) (t • b) (t • H) p i x)
      (simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x)
  have hη (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      DifferentiableAt ℝ (fun z : Vec l => η (A.param i z)) x :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by simp)
  have hRaw : Q i x = Q j y := hg.physicalHeightValueCovector_eq_of_overlap hU hk
    (t • a) (t • b) (t • H) η p hp hbU (ha.const_smul t) (hb.const_smul t)
    hx hy he (hHx.const_smul t) (hHy.const_smul t) (hη i x hx) (hη j y hy) hregx hregy
  have hPow : p.1 ^ (k-1) = p.1 * p.1 ^ (k-2) := by
    rw [← pow_succ']; congr 1; omega
  have hScale (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      C i x = p.1 * Q i x := by
    let μ := Real.sqrt (linkChartMetric (A.param i) x).det
    have hμ : μ ≠ 0 := (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
    have hpw := simonPhysicalAmplitudeChartCoefficient_height_zero_eq_covariant hs v hk hk₂
      (t • a) (t • b) (t • H) p hp i hx u
    have hz := simonTranslationCovariantTrialJet_smul a b H t p i x
    have hident : (p.1 ^ (k-1) * μ) * Q i x / p.1 ^ (k-2) = μ * C i x :=
      hpw.trans (congrArg (fun z : 𝒥 => μ * fderiv ℝ
        (simonCovariantAreaFirstJetDensity A v hk i x) z (simonCovariantHeightTestJet A u i x)) hz)
    apply mul_left_cancel₀ hμ
    refine hident.symm.trans ?_
    calc
      _ = p.1 ^ (k-2) * (μ * (p.1 * Q i x)) / p.1 ^ (k-2) := by rw [hPow]; ring
      _ = _ := mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')
  exact (hScale i x hx).trans ((congrArg (p.1 * ·) hRaw).trans (hScale j y hy).symm)

private theorem HasSimonGaugeModelGeometry.eventually_positive_heightAmplitude_chart
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l +1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hH : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x)) :
    ∀ᶠ t : ℝ in 𝓝 0, t • b p ∈ U ∧ 0 < simonPhysicalFieldArea A v (t • a) (t • b) (t • H) p i x := by
  let G := simonPhysicalFieldJet A a b H p i x
  let W (t : ℝ) := simonAreaFirstJetDensity A v hk i x (t • G)
  let tpair (t : ℝ) : Vec l × 𝒥 := (x,t • G)
  have hZero : (0 : ℝ) • G = 0 := zero_smul ℝ G
  have hz : tpair 0 = (x, (0 : 𝒥)) := congrArg (fun z : 𝒥 => (x,z)) hZero
  have hD := hg.contDiffAt_simonAreaFirstJetDensity_chart_zero hU h₀ hv hk i (n := n) hx
  have hray : ContinuousAt (fun t : ℝ => t • G) (0 : ℝ) :=
    (ContinuousLinearMap.toSpanSingleton ℝ G).continuous.continuousAt
  have htPair : ContinuousAt tpair 0 := continuousAt_const.prodMk hray
  have hD' : ContinuousAt (fun z : Vec l × 𝒥 => simonAreaFirstJetDensity A v hk i z.1 z.2) (tpair 0) :=
    (congrArg (ContinuousAt (fun z : Vec l × 𝒥 => simonAreaFirstJetDensity A v hk i z.1 z.2)) hz).mpr hD.continuousAt
  have hw : ContinuousAt W (0 : ℝ) := by
    change ContinuousAt ((fun z : Vec l × 𝒥 => simonAreaFirstJetDensity A v hk i z.1 z.2) ∘
      tpair) (0 : ℝ)
    exact hD'.comp htPair
  have hAtZero : W 0 = 1 := (congrArg (simonAreaFirstJetDensity A v hk i x) hZero).trans
    (simonAreaFirstJetDensity_zero hs v hv n hk i hx)
  have hW₀ : 0 < W 0 := hAtZero.symm ▸ zero_lt_one
  have hlabel : ContinuousAt (fun t : ℝ => t • b p) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ (b p)).continuous.continuousAt
  have hLabel₀ : (0 : ℝ) • b p ∈ U := (zero_smul ℝ (b p)).symm ▸ h₀
  filter_upwards [hlabel.preimage_mem_nhds (hU.mem_nhds hLabel₀),
    hw.preimage_mem_nhds (Ioi_mem_nhds hW₀)] with t ht hW
  refine ⟨ht, ?_⟩
  have hArea := hg.simonPhysicalFieldArea_eq_jetDensity hU hk (t • a) (t • b) (t • H) p i
    hp hx ht (ha.const_smul t) (hb.const_smul t) (hH.const_smul t)
  exact (hArea.trans (congrArg (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet_smul a b H t p i x))).symm ▸ hW

private theorem HasSimonGaugeModelGeometry.differentiableAt_highHeightTaylorCovector_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    DifferentiableAt ℝ (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)) 0 := by
  obtain ⟨_,_,_,_,hDir,hTr,_⟩ := hg
  have h := contDiffAt_simonCovariantAreaFirstJetDensity (n := n) hs hU h₀ v hv hk i (hDir i) (hTr i) hx
  have hC := h.comp (0 : 𝒥) (f := fun z : 𝒥 => (x,z)) (contDiffAt_const.prodMk contDiffAt_id)
  exact (hC.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

private theorem heightCovectorRay_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] ℝ) (hJ : DifferentiableAt ℝ J 0) (z w : E) :
    let M (t : ℝ) := J (t • z) w
    (J z - J 0 - fderiv ℝ J 0 z) w = M 1 - M 0 - deriv M 0 := by
  intro M
  have h : deriv M 0 = fderiv ℝ J 0 z w := by
    simpa only [one_mul] using (hasDerivAt_heightCovectorRay J hJ z w 1).deriv
  simp only [ContinuousLinearMap.sub_apply, h, M, one_smul, zero_smul]

private theorem scalar_heightTaylorResidual_congr (F G : ℝ → ℝ) (hOne : F 1 = G 1)
    (hNear : F =ᶠ[𝓝 (0 : ℝ)] G) : F 1 - F 0 - deriv F 0 = G 1 - G 0 - deriv G 0 := by
  rw [hOne, hNear.self_of_nhds, hNear.deriv_eq]

private theorem HasSimonGaugeModelGeometry.heightAmplitude_one_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p,y))
    (hregx : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x))
    (hregy : 0 < simonAreaFirstJetDensity A v hk j y (simonPhysicalFieldJet A a b H p j y))
    (u : SmoothNormalSection A) : simonCovariantHeightTestAmplitude v hk a b H p u i x 1 =
      simonCovariantHeightTestAmplitude v hk a b H p u j y 1 := by
  have hOneLabel : (1 : ℝ) • b p ∈ U := (one_smul ℝ (b p)).symm ▸ hbU
  let P (i : Fin A.count) (x : Vec l) (a : Point n → Vec d)
      (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d)) :=
    simonPhysicalFieldArea A v a b H p i x
  have heq (i : Fin A.count) (x : Vec l) :
      P i x ((1 : ℝ) • a) ((1 : ℝ) • b) ((1 : ℝ) • H) = P i x a b H := by
    calc
      _ = P i x a ((1 : ℝ) • b) ((1 : ℝ) • H) :=
        congrArg (fun a' => P i x a' ((1 : ℝ) • b) ((1 : ℝ) • H)) (one_smul ℝ a)
      _ = P i x a b ((1 : ℝ) • H) := congrArg (fun b' => P i x a b' ((1 : ℝ) • H)) (one_smul ℝ b)
      _ = _ := congrArg (P i x a b) (one_smul ℝ H)
  have hx₀ : 0 < P i x a b H :=
    (congrArg (fun y : ℝ => 0 < y)
      (hg.simonPhysicalFieldArea_eq_jetDensity hU hk a b H p i hp hx hbU ha hb hHx)).mpr hregx
  have hy₀ : 0 < P j y a b H :=
    (congrArg (fun y : ℝ => 0 < y)
      (hg.simonPhysicalFieldArea_eq_jetDensity hU hk a b H p j hp hy hbU ha hb hHy)).mpr hregy
  have hx₁ : 0 < P i x ((1 : ℝ) • a) ((1 : ℝ) • b) ((1 : ℝ) • H) := (heq i x).symm ▸ hx₀
  have hy₁ : 0 < P j y ((1 : ℝ) • a) ((1 : ℝ) • b) ((1 : ℝ) • H) := (heq j y).symm ▸ hy₀
  exact hg.covariantHeightTestAmplitude_eq_of_overlap hU hk hk₂ a b H p hp u 1 hOneLabel ha hb
    (i := i) (j := j) (x := x) (y := y) hx hy he hHx hHy hx₁ hy₁

private theorem HasSimonGaugeModelGeometry.heightAmplitude_eq_near_zero_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l+1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p,y))
    (u : SmoothNormalSection A) : simonCovariantHeightTestAmplitude v hk a b H p u i x =ᶠ[𝓝 (0 : ℝ)]
      simonCovariantHeightTestAmplitude v hk a b H p u j y := by
  filter_upwards [hg.eventually_positive_heightAmplitude_chart hU h₀ hv hk a b H p hp ha hb i hx hHx,
    hg.eventually_positive_heightAmplitude_chart hU h₀ hv hk a b H p hp ha hb j hy hHy]
    with t ht hty
  exact hg.covariantHeightTestAmplitude_eq_of_overlap hU hk hk₂ a b H p hp u t ht.1 ha hb
    (i := i) (j := j) (x := x) (y := y) hx hy he hHx hHy ht.2 hty.2

set_option maxHeartbeats 3500000 in
/-- The Taylor remainder of the unweighted covariant height pairing is
intrinsic on overlaps of regular charts. -/
theorem HasSimonGaugeModelGeometry.highHeightTaylorCovector_pairing_eq_of_overlap
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l+1) (hk₂ : 2 ≤ k) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hHx : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hHy : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param j z.2)) (p,y))
    (hregx : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x))
    (hregy : 0 < simonAreaFirstJetDensity A v hk j y (simonPhysicalFieldJet A a b H p j y))
    (u : SmoothNormalSection A) :
    let J (i : Fin A.count) (x : Vec l) := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    let z (i : Fin A.count) (x : Vec l) := simonTranslationCovariantTrialJet A a b H p i x
    let Q (i : Fin A.count) (x : Vec l) := J i x (z i x) - J i x 0 - fderiv ℝ (J i x) 0 (z i x)
    Q i x (simonCovariantHeightTestJet A u i x) = Q j y (simonCovariantHeightTestJet A u j y) := by
  intro J z Q
  let V (i : Fin A.count) (x : Vec l) := simonCovariantHeightTestAmplitude v hk a b H p u i x
  have hnear : V i x =ᶠ[𝓝 (0 : ℝ)] V j y := hg.heightAmplitude_eq_near_zero_of_overlap
    hU h₀ hv hk hk₂ a b H p hp ha hb hx hy he hHx hHy u
  have h1 : V i x 1 = V j y 1 := hg.heightAmplitude_one_eq_of_overlap hU hk hk₂ a b H p hp hbU
    ha hb hx hy he hHx hHy hregx hregy u
  have hRem (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      Q i x (simonCovariantHeightTestJet A u i x) = V i x 1 - V i x 0 - deriv (V i x) 0 :=
    heightCovectorRay_remainder (J i x) (hg.differentiableAt_highHeightTaylorCovector_zero hU h₀ hv hk i hx)
      (z i x) (simonCovariantHeightTestJet A u i x)
  exact (hRem i x hx).trans ((scalar_heightTaylorResidual_congr (V i x) (V j y) h1 hnear).trans (hRem j y hy).symm)

end
end Schauder.Analyticity
