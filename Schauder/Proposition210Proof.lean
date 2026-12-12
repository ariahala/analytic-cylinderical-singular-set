import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedHighEstimate
import Schauder.Estimates.FixedDomain.Minimal.LinkDegreeOneFinite
import Schauder.Estimates.FixedDomain.Minimal.MinimalConeBlocks
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric
import Schauder.Proposition42Proof
import Schauder.Proposition43Proof

/-! Proposition 2.10 of the cylindrical Schauder estimates. -/

namespace Schauder

open Set
open scoped ContDiff ENNReal NNReal

set_option maxHeartbeats 800000 in
/-- The fixed-domain minimal-submanifold estimate, in the full conical norm. -/
theorem proposition_2_10_proved (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (Γ : Set (Vec (k + m))) (n : ℕ) (hn : 1 ≤ n)
    (σS : ℝ) (hσS₀ : 0 < σS) (hσS₁ : σS < 1) :
    proposition_2_10 k m hk hm Γ n hn σS hσS₀ hσS₁ := by
  cases k with
  | zero => omega
  | succ l =>
    intro s hs α hα
    by_cases hα₁ : α < 1
    · have hl : 1 ≤ l := by omega
      have hs' : (l : ℝ) / 2 + 2 < (s : ℝ) := by
        simpa only [Nat.cast_succ, add_sub_cancel_right] using hs
      obtain ⟨C_H, hC_H⟩ := exists_minimal_fixed_high_estimate l m n s hl hm hn hs' Γ α hα hα₁
      obtain ⟨C₀, hC₀⟩ := proposition_4_2_proved (l + 1) n hk hn α hα hα₁
      obtain ⟨C₁, hC₁⟩ := proposition_4_3_proved (l + 1) n (by omega) hn α hα hα₁
      let D : ℝ≥0 := (↑(l + 1 + m) : ℝ≥0) + 5
      refine ⟨D * C_H + C₀ + C₁, ?_⟩
      intro A hA αsp hsp hαB zH z0 z1 fH f0 f1 q hHigh hq hqBound
        hz₀ hz₀Bound hz₁ hz₁Bound hEqH hEq₀ hEq₁ hW₀ hW₁ Y hY anchor R hs₂
      change cylHolder α 1 fH + cylHolder α 1 f0 + cylHolder α 1 f1 < ⊤ at hY
      obtain ⟨hYH0, hf₁⟩ := ENNReal.add_lt_top.mp hY
      obtain ⟨hfH, hf₀⟩ := ENNReal.add_lt_top.mp hYH0
      have hαsp : (α : ℝ) < min 1 αsp :=
        lt_min ((lt_min_iff.mp hαB).1.trans hσS₁) (lt_min_iff.mp hαB).2
      have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
        simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
      let _ : FiniteDimensional ℝ (linkDegreeOneSubspace A (l + 1)) :=
        finiteDimensional_linkDegreeOneSubspace A hsphere (l + 1)
      obtain ⟨Q, G, hQ, hG, hHest⟩ :=
        hC_H A hA αsp hsp hαsp zH fH (fun p hp => (hHigh p hp).1) hq hqBound hfH hEqH
      have hzH : EqOn zH (fun p => p.1 • q p) (cylinder n 1) := by
        intro p hp
        change zH p = p.1 • p.1⁻¹ • zH p
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hp.1.1), one_smul]
      obtain ⟨U, M, H, hBlocks, hConv⟩ :=
        exists_coneAngularBlocks_of_normalized_jets A hsphere hs₂
          (metricLinkTensorCLM A hsphere s) (norm_metricLinkTensorCLM_le A hsphere s)
          (linkTensorValueComponent_metricLinkTensorCLM A hsphere (s := s)) α zH q hq hzH Q G hQ hG
      have hZ₀ := (hC₀ m hm z0 f0 hz₀ hz₀Bound hf₀ hEq₀ hW₀).1
      have hZ₁ := (hC₁ (linkDegreeOneSubspace A (l + 1)) z1 f1 hz₁ hz₁Bound hf₁ hEq₁ hW₁).2.1
      have hBudgetH : cylHolder α 1 fH + cylSup 1 zH ≤ Y + anchor :=
        add_le_add (le_self_add.trans le_self_add) (le_self_add.trans le_self_add)
      have hBudget₀ : cylHolder α 1 f0 + cylSup 1 z0 ≤ Y + anchor :=
        add_le_add (le_add_self.trans le_self_add) (le_add_self.trans le_self_add)
      have hBudget₁ : cylHolder α 1 f1 + cylSup 1 (fun p => p.1 • z1 p) ≤ Y + anchor :=
        add_le_add le_add_self le_add_self
      have hHest' := hConv.trans (mul_le_mul_right (hHest.trans
        (mul_le_mul_right hBudgetH (C_H : ℝ≥0∞))) ((↑(l + 1 + m) : ℝ≥0∞) + 5))
      have hSum := add_le_add (add_le_add hHest' (hZ₀.trans
        (mul_le_mul_right hBudget₀ (C₀ : ℝ≥0∞))))
        (hZ₁.trans (mul_le_mul_right hBudget₁ (C₁ : ℝ≥0∞)))
      refine ⟨U, M, H, hBlocks, ?_⟩
      have hgrad : (fun p : Point n => p.1 • cylGradient z1 p) = rCylGradient z1 := rfl
      have hhess : (fun p : Point n => p.1 • weightedHessian z1 p) = rSqCylHessian z1 := rfl
      simpa only [R, D, hgrad, hhess, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_ofNat, ← mul_assoc, add_mul, ← add_assoc] using hSum
    · refine ⟨0, ?_⟩
      intro A hA αsp hsp hαB
      exact (hα₁ (by exact_mod_cast ((lt_min_iff.mp hαB).1.trans hσS₁))).elim

end Schauder
