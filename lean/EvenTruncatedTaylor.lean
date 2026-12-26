/- SPDX-License-Identifier: MIT -/
import TaylorThirdIdentity
import TruncatedSquarePrimitive
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

theorem even_truncated_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (he : Function.Even f) (hz : iteratedDeriv 1 f 0 = 0)
    {x R : ℝ} (hR : |x| ≤ R) :
    f x = f 0 + iteratedDeriv 2 f 0*x^2/2 +
      ∫ c in (0:ℝ)..R, truncSquare c x /2 * iteratedDeriv 3 f c := by
  have hA : f |x| = f x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx), he x]
  have hSq : |x|^2 = x^2 := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx)]; ring
  have h := taylor_third_nonneg hf hz (abs_nonneg x)
  rw [hA,hSq] at h
  have hC : Continuous (fun c : ℝ => truncSquare c x /2 * iteratedDeriv 3 f c) := by
    have hD := hf.continuous_iteratedDeriv' 3
    unfold truncSquare
    fun_prop
  have hInt : (∫ c in (0:ℝ)..|x|, ((|x|-c)^2/2)*iteratedDeriv 3 f c) =
      ∫ c in (0:ℝ)..|x|, truncSquare c x /2*iteratedDeriv 3 f c := by
    apply intervalIntegral.integral_congr
    intro c hc
    have hle : c ≤ |x| := by
      rw [uIcc_of_le (abs_nonneg x)] at hc
      exact hc.2
    change ((|x|-c)^2/2)*iteratedDeriv 3 f c =
      truncSquare c x /2*iteratedDeriv 3 f c
    rw [truncSquare, max_eq_left (sub_nonneg.mpr hle)]
  have hTail : (∫ c in |x|..R, truncSquare c x /2*iteratedDeriv 3 f c) = 0 := by
    calc
      _ = ∫ _c in |x|..R, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro c hc
        rw [uIcc_of_le hR] at hc
        change truncSquare c x /2*iteratedDeriv 3 f c = 0
        rw [truncSquare, max_eq_right (sub_nonpos.mpr hc.1)]
        ring
      _ = 0 := intervalIntegral.integral_zero
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) (0:ℝ) |x|) (hC.intervalIntegrable (μ := volume) |x| R)
  rw [hTail, add_zero] at hSplit
  rw [hInt,hSplit] at h
  exact h

#print axioms even_truncated_taylor
end
end PowerDistance
