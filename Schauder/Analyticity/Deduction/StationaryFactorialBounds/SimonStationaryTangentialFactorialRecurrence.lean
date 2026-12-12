import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialFirstOrder
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialPhysical
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialFactorialBound

/-! # Theorem A: tangential recurrence of the stationary physical solution -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 2200000

local instance stationaryFactorialRecurrenceArgumentGroup {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryFactorialRecurrenceArgumentSpace {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- For the normalized stationary fields the finite-difference argument
constructs every coordinate derivative trial. Their actual eight-term
norms satisfy the nested-radius recurrence with a single inverse gap and
the factorial ordered-composition remainder of the manuscript. -/
theorem HasSimonGaugeModelGeometry.exists_stationaryTangentialFactorialRecurrence
    {l m n s : ℕ} {Γ : Set (Vec (l+1+m))} {A : LinkAtlas l Γ} [CompactSpace Γ]
    {sphere : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A (l+1))}
    {v : linkDegreeOneSubspace A (l+1) → NormalSection Γ}
    (hg : HasSimonGaugeModelGeometry A sphere (l+1) n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A (l+1)) (cover : AnnularChartCover A)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A (l+1))
    (hs : (l:ℝ)/2+2 < ((s+3:ℕ):ℝ)) (σ αsp : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hsp : is_spectral_exponent A (l+1) αsp) (α : ℝ≥0) (hα : 0 < α) (hαsp : (α:ℝ) < min σ αsp) :
    ∃ (δ : ℝ≥0) (K C Λ : ℝ) (D : ℝ≥0) (Lfac : ℝ), 0 < δ ∧ 0 < K ∧ 0 < C ∧ 0 < Λ ∧ 0 < Lfac ∧
      ∀ {M : VarifoldMeasure (l+1+m+n)} {Φ : Vec n → Vec (l+1+m)} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {τ ε R C₀ : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A (l+1))}
        {P : SimonPhysicalSlice chart sphere M Φ b v bounds σ τ ε R C₀ Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice cover J L →
        IsMultiplicityOneStationary (l+1+n) M → 0 < τ →
        (∀ a : SimonAnnularCenter n τ, (P.gauge a.val).2 ∈ U) →
        ∀ {B : ℝ}, 0 ≤ B → P.HasUnitMixedControl (s+3) (by omega) α B → ENNReal.ofReal B < (δ:ℝ≥0∞) →
        ∃ (T : SimonWeakTranslationTrial A (l+1) n (s+3) 1) (f : Point n → SimonMixedSourceRange A (l+1) (s+3)),
          T.HasCanonicalAngular ∧ T.center = P.unitCenter ∧ T.label = P.unitLabel ∧
          T.height = (fun p => (τ/16)⁻¹ • P.sobolevHeight (s+3) (spineRescale 0 (τ/16) p)) ∧
          T.mixedSeminorm α ≤ ENNReal.ofReal B ∧
          (∀ p ∈ cylinder n 1, T.IsPhysicalMixedSource sphere cover v rfl hl hc
            (by simpa [Vec] using hs) p (f p)) ∧
          (∀ o {R : ℝ}, 1/2 ≤ R → R < 1 → ∀ j : Fin o → Fin n, Nonempty (StationaryTangentialWord T f α o j R)) ∧
          T.HasFactorialCoefficientRecurrence α B K C Λ D ∧
          ∀ o, T.tangentialCoefficient α o (1/2) ≤ ENNReal.ofReal (B*Lfac^o*(o.factorial:ℝ)) := by
  obtain ⟨C₁,hC₁⟩ := exists_controlsTangentialDifferences l m n (s+3) hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  obtain ⟨D,hD⟩ := exists_controlsTangentialDerivative l m n (s+3) hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  have hdim : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by simpa [Vec] using hs
  obtain ⟨F,δ₀,K₀,hδ₀,hK₀,ha,hz,hd,physical⟩ := hg.exists_unitStationaryMixedSystem hU h₀ hv chart cover
    rfl hl hc hint hdim
  have hα₁ : α ≤ 1 := by exact_mod_cast ((lt_min_iff.mp hαsp).1.trans hσ₁).le
  obtain ⟨δ₁,c,hδ₁,hc',inductionStep⟩ := exists_stationaryFiniteOrder_scale hα hα₁
    (hC₁ A hc αsp hsp hαsp) sphere (by omega) (by omega) ha hz hd K₀ hK₀
  obtain ⟨δ₂,K,C,Λ,hδ₂,hK,hC,hΛ,coef⟩ := exists_stationaryCoefficient_scale hα
    (hD A hc αsp hsp hαsp) sphere ha hz hd
  obtain ⟨β,Lfac,hβ,hLfac,hfac⟩ := exists_stationaryTangentialFactorialBound
    (A := A) (k := l+1) (n := n) (s := s+3) K C Λ D hK.le hC.le hΛ.le D.coe_nonneg
  let η : ℝ≥0 := ⟨1/(4*(c+1)),by positivity⟩
  let β₀ : ℝ≥0 := ⟨β,hβ.le⟩
  let δ := min (min δ₀ δ₁) (min δ₂ (min η β₀))
  have hη : 0 < η := by change (0:ℝ) < 1/(4*(c+1)); positivity
  refine ⟨δ,K,C,Λ,D,Lfac,lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ (lt_min hη hβ)),hK,hC,hΛ,hLfac,?_⟩
  intro M Φ b bounds τ ε R C₀ Cs q P J L E hM hτ hb B hB hCtrl hsmall
  have small {x : ℝ≥0} (h : δ ≤ x) := hsmall.trans_le (ENNReal.coe_le_coe.mpr h)
  have s₀ := small ((min_le_left _ _).trans (min_le_left _ _))
  have s₁ := small ((min_le_left _ _).trans (min_le_right _ _))
  have s₂ := small ((min_le_right _ _).trans (min_le_left _ _))
  have sη := small ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have sβ := small ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBβ : B ≤ β := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).2 sβ
    change (ENNReal.ofReal B).toReal < β at h
    simpa only [ENNReal.toReal_ofReal hB] using h.le
  have hBη : B < 1/(4*(c+1)) := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).2 sη
    change (ENNReal.ofReal B).toReal < 1/(4*(c+1)) at h
    simpa only [ENNReal.toReal_ofReal hB] using h
  have hAbs : c*B ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(c+1))).mp hBη
    nlinarith only [h,hB]
  obtain ⟨T,hcan,hcenter,hlabel,hheight,_,hBound,hPhys,hSys,hY,hDiff⟩ :=
    physical E hM hτ hb hα hCtrl s₀
  have hX : T.mixedSeminorm α ≤ ENNReal.ofReal B := le_self_add.trans hBound
  have hu := P.contDiffOn_unitWeakTrial_mixedArguments hτ (by omega) T hcan hcenter hlabel hheight
  obtain ⟨hf,words⟩ := inductionStep T hcan hu hB hX s₁ hAbs hSys (hY.trans_lt ENNReal.ofReal_lt_top) hDiff
  have hrec := coef T hu hB hX s₂ hf words
  exact ⟨T,F ∘ T.mixedArguments,hcan,hcenter,hlabel,hheight,hX,hPhys,words,hrec,hfac α T B hB hBβ hX hrec⟩

end
end Schauder.Analyticity
