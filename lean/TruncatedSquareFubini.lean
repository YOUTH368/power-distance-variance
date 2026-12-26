/- SPDX-License-Identifier: MIT -/
import IntervalTaylorTransfer
import Mathlib.MeasureTheory.Integral.Prod
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

theorem truncSquareMixture_eq_interval_integral {μ : Measure ℝ} [SFinite μ]
    {l u : ℝ} (hl : 0 < l)
    (hProd : Integrable (fun p : ℝ × ℝ => truncSquare p.2 (Real.sqrt u-p.1))
      ((volume.restrict (Ioc (-l) l)).prod μ)) :
    truncSquareMixture μ l u =
      (∫ y in -l..l, ∫ c, truncSquare c (Real.sqrt u-y) ∂μ)/(2*l) := by
  have hle : -l ≤ l := by linarith
  unfold truncSquareMixture truncSquareExpectation
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [integral_div]
  congr 1
  exact (integral_integral_swap (f := fun y c : ℝ => truncSquare c (Real.sqrt u-y)) hProd).symm

#print axioms truncSquareMixture_eq_interval_integral
end
end PowerDistance
