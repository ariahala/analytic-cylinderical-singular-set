import Schauder.Estimates.Translation.Forcing.ForcingTraceExtension
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_flux_extend_forcing_slices :
∀ {n d : ℕ} {α K : ℝ≥0} (hα : 0 < α) (f : Point n → Vec d),
    cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    let I := Set.Ioo (0 : ℝ) 1
    ∃ F : I → Vec n → Vec d,
      (∀ (r : I) (y : Vec n), y ∈ Metric.ball (0 : Vec n) 1 → F r y = f (r.1, y)) ∧
      (∀ (r : I) y, ‖F r y‖ ≤ (K : ℝ) * r.1 ^ (α : ℝ)) ∧
      ∀ (r s : I) y w,
        ‖F r y - F s w‖ ≤ (K : ℝ) * (|r.1 - s.1| + ‖y - w‖) ^ (α : ℝ) := by
  intro n d α K hα f hf hsize
  let I := Set.Ioo (0 : ℝ) 1
  let B := Metric.ball (0 : Vec n) 1
  let D := Metric.closedBall (0 : Vec n) 1
  have hαreal : 0 ≤ (α : ℝ) := (show 0 < (α : ℝ) from hα).le
  have hfinite : cylHolder α 1 f < ⊤ := hf.trans_lt (by simp)
  have hconst : (cylHolder α 1 f).toReal ≤ (K : ℝ) := by
    simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono (show (K : ℝ≥0∞) ≠ ⊤ by simp) hf
  have hmem (r : I) (y : B) : (r.val, y.val) ∈ cylinder n 1 :=
    ⟨r.property, y.property⟩
  have hjoint (r s : I) (y w : B) :
      ‖f (r.val, y.val) - f (s.val, w.val)‖ ≤
        (K : ℝ) * (|r.val - s.val| + ‖y.val - w.val‖) ^ (α : ℝ) := by
    have hinc := norm_sub_le_cylHolder_mul_on hfinite (hmem r y) (hmem s w)
    unfold jointDist at hinc
    exact hinc.trans (mul_le_mul_of_nonneg_right hconst
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  have hext (r : I) :
      ∃ G : D → Vec d, Continuous G ∧
        (∀ y : B, G ⟨y.val, Metric.ball_subset_closedBall y.property⟩ = f (r.val, y.val)) ∧
        (∀ y, ‖G y‖ ≤ (K : ℝ)) ∧
        ∀ y w, ‖G y - G w‖ ≤ (K : ℝ) * ‖y.val - w.val‖ ^ (α : ℝ) := by
    apply extend_trace_to_closed_ball hα (F := fun y : B => f (r.val, y.val))
    · intro y
      have hrpow : r.val ^ (α : ℝ) ≤ 1 := by
        calc
          r.val ^ (α : ℝ) ≤ (1 : ℝ) ^ (α : ℝ) :=
            Real.rpow_le_rpow r.property.1.le r.property.2.le hαreal
          _ = 1 := Real.one_rpow _
      calc
        ‖f (r.val, y.val)‖ ≤ (K : ℝ) * r.val ^ (α : ℝ) :=
          hsize (r.val, y.val) (hmem r y)
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow K.coe_nonneg
        _ = (K : ℝ) := mul_one _
    · intro y w
      simpa only [sub_self, abs_zero, zero_add] using hjoint r r y w
  choose Gc hcont hagree _hnorm _hholder using hext
  have hBD : B ⊆ D := Metric.ball_subset_closedBall
  let e : B → D := Set.inclusion hBD
  have hd : DenseRange e := by
    apply (denseRange_inclusion_iff hBD).2
    rw [show closure B = D from closure_ball (0 : Vec n) one_ne_zero]
  have hagree_e (r : I) (y : B) : Gc r (e y) = f (r.val, y.val) := hagree r y
  have hsharp (r : I) (y : D) :
      ‖Gc r y‖ ≤ (K : ℝ) * r.val ^ (α : ℝ) := by
    have hclosed : IsClosed {z : D | ‖Gc r z‖ ≤ (K : ℝ) * r.val ^ (α : ℝ)} :=
      isClosed_le (hcont r).norm continuous_const
    have hbound (z : B) : ‖Gc r (e z)‖ ≤ (K : ℝ) * r.val ^ (α : ℝ) := by
      rw [hagree_e r z]
      exact hsize (r.val, z.val) (hmem r z)
    exact hd.induction_on y hclosed hbound
  have hjoint_closed (r s : I) (y w : D) :
      ‖Gc r y - Gc s w‖ ≤
        (K : ℝ) * (|r.val - s.val| + ‖y.val - w.val‖) ^ (α : ℝ) := by
    have hdiff : Continuous (fun p : D × D => p.1.val - p.2.val) :=
      (continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)
    have hbase : Continuous (fun p : D × D => |r.val - s.val| + ‖p.1.val - p.2.val‖) :=
      continuous_const.add hdiff.norm
    have hpow : Continuous (fun p : D × D =>
        (|r.val - s.val| + ‖p.1.val - p.2.val‖) ^ (α : ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact hbase.continuousAt.rpow_const (Or.inr hαreal)
    have hclosed : IsClosed {p : D × D |
        ‖Gc r p.1 - Gc s p.2‖ ≤
          (K : ℝ) * (|r.val - s.val| + ‖p.1.val - p.2.val‖) ^ (α : ℝ)} :=
      isClosed_le (((hcont r).comp continuous_fst).sub ((hcont s).comp continuous_snd)).norm
        (continuous_const.mul hpow)
    have hbound (u v : B) :
        ‖Gc r (e u) - Gc s (e v)‖ ≤
          (K : ℝ) * (|r.val - s.val| + ‖(e u).val - (e v).val‖) ^ (α : ℝ) := by
      rw [hagree_e r u, hagree_e s v]
      exact hjoint r s u v
    exact hd.induction_on₂ hclosed hbound y w
  obtain ⟨P, hfix, hP⟩ := exists_nonexpansive_unit_ball_retraction n
  refine ⟨fun (r : I) y => Gc r (P y), ?_, fun r y => hsharp r (P y), ?_⟩
  · intro r y hy
    have heq : P y = e ⟨y, hy⟩ := Subtype.ext (hfix y (hBD hy))
    change Gc r (P y) = f (r.val, y)
    rw [heq]
    exact hagree_e r ⟨y, hy⟩
  · intro r s y w
    exact (hjoint_closed r s (P y) (P w)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
          (add_le_add le_rfl (hP y w)) hαreal) K.coe_nonneg)

end Schauder
