/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

theorem taylor_third_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hzero : iteratedDeriv 1 f 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    f x = f 0 + (iteratedDeriv 2 f 0)*x^2/2 +
      ∫ t in (0:ℝ)..x, ((x-t)^2/2)*iteratedDeriv 3 f t := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hne : (0:ℝ) ≠ x := ne_of_lt hx
  have hd : UniqueDiffOn ℝ (uIcc (0:ℝ) x) := uniqueDiffOn_uIcc hne
  have h0 : (0:ℝ) ∈ uIcc (0:ℝ) x := left_mem_uIcc
  have h1 : iteratedDerivWithin 1 f (uIcc (0:ℝ) x) 0 =
      iteratedDeriv 1 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hd (hf.of_le (by norm_num)).contDiffAt h0
  have h2 : iteratedDerivWithin 2 f (uIcc (0:ℝ) x) 0 =
      iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hd (hf.of_le (by norm_num)).contDiffAt h0
  have ht := taylor_integral_remainder (n := 2) (x₀ := 0) (x := x) hf.contDiffOn
  have hPoly : taylorWithinEval f 2 (uIcc (0:ℝ) x) 0 x =
      f 0 + iteratedDeriv 2 f 0*x^2/2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    norm_num [h1,h2,hzero, smul_eq_mul]; ring
  have hInt : (∫ t in (0:ℝ)..x, ((x-t)^2/(Nat.factorial 2 : ℝ)) •
      iteratedDerivWithin (2+1) f (uIcc (0:ℝ) x) t) =
        ∫ t in (0:ℝ)..x, ((x-t)^2/2)*iteratedDeriv 3 f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change ((x-t)^2/(Nat.factorial 2 : ℝ)) • iteratedDerivWithin 3 f (uIcc (0:ℝ) x) t =
      ((x-t)^2/2)*iteratedDeriv 3 f t
    rw [iteratedDerivWithin_eq_iteratedDeriv hd hf.contDiffAt ht]
    norm_num [smul_eq_mul]
  rw [hPoly, hInt] at ht
  linarith

#print axioms taylor_third_nonneg
end
end PowerDistance
