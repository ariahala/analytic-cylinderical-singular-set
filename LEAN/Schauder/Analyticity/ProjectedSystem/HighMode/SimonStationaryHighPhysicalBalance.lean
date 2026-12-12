import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedNormalization
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiPointwise

/-! # The stationary high balance in physical test coordinates -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

set_option cleanup.letToHave false in
/-- The tested Euler balance vanishes on the original physical fields of a
stationary slice, against each smooth high normal section of the link. -/
theorem physicalTestedHighHeightBalance_eq_zero
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l + 1)
    {U : Set (linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u)) (p : SimonAnnularCenter n τ) :
    simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1) (fun y => (P.gauge y).2)
      P.height 0 0 (simonJacobiFixedField A u) p.val = 0 := by
  let G := simonPhysicalAmplitudeCoefficient A D v hk
    (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height 0 0 (simonJacobiFixedField A u)
  let F := P.weightedShapeCoefficient D hk (P.normalHeightShape u)
  have hCoeff (a : Fin ((n + 1) + 1)) : G a =ᶠ[𝓝 p.val] F a := by
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z hz
    let c : SimonAnnularCenter n τ := ⟨z, hz⟩
    cases a using Fin.cases with
    | zero =>
        have hPhysical := E.physicalAmplitudeCoefficient_eq_intrinsicModes hk hU hg hb c
          0 0 u (0 : Fin (n + 1))
        exact hPhysical.2.2.2.2.1.trans
          (E.weightedShapeCoefficient_normalHeight_eq hk p u hU hg hb hz 0).symm
    | succ j =>
        have hPhysical := E.physicalAmplitudeCoefficient_eq_intrinsicModes hk hU hg hb c 0 0 u j
        have hWeighted := E.weightedShapeCoefficient_normalHeight_eq hk p u hU hg hb hz j.succ
        exact hPhysical.2.2.2.2.2.trans ((by simpa only [Fin.cases_succ, div_one] using hWeighted :
          F j.succ z = z.1^l * P.intrinsicNormalHeightCoefficient D hk u j.succ z).symm)
  have hDiv := (E.highHeightBalance hM hk p hU hg hb u hu p).2
  change (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (G j.succ) p.val) - G 0 p.val = 0
  simp only [dirDeriv, (hCoeff _).fderiv_eq, (hCoeff 0).eq_of_nhds]
  exact sub_eq_zero.mpr hDiv

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
