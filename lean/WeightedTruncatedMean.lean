/- SPDX-License-Identifier: MIT -/
import TruncatedSquareFubini
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

def weightedTruncatedMean (l R : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ c in (0:ℝ)..R, w c*truncSquareExpectation l c u

theorem weightedIntegrable {l R : ℝ} {w : ℝ → ℝ}
    (hR : 0≤R) (hw : Continuous w) (u : ℝ) :
    IntervalIntegrable (fun c => w c*truncSquareExpectation l c u) volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hR]
  apply (hw.continuousOn.mul (g := fun c => truncSquarePotential l c u) ?_).congr
  · intro c hc
    change w c * truncSquareExpectation l c u = w c * truncSquarePotential l c u
    rw [truncSquarePotential_eq_expectation hc.1]
  · unfold truncSquarePotential truncSquarePrimitive truncCube
    fun_prop

theorem weightedTruncatedMean_convex {l R : ℝ} {w : ℝ → ℝ}
    (hl : 0<l) (hR : 0≤R) (hw : Continuous w)
    (hpos : ∀ c ∈ Icc 0 R, 0≤w c) :
    ConvexOn ℝ (Ici 0) (weightedTruncatedMean l R w) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change weightedTruncatedMean l R w (a*x+b*y) ≤
    a*weightedTruncatedMean l R w x+b*weightedTruncatedMean l R w y
  have haInt := (weightedIntegrable (l := l) hR hw x).const_mul a
  have hbInt := (weightedIntegrable (l := l) hR hw y).const_mul b
  have h := intervalIntegral.integral_mono_on hR (weightedIntegrable (l := l) hR hw (a*x+b*y))
      (haInt.add hbInt) (fun c hc => ?_)
  · change (∫ c in (0:ℝ)..R, w c*truncSquareExpectation l c (a*x+b*y)) ≤
      ∫ c in (0:ℝ)..R, a*(w c*truncSquareExpectation l c x)+b*(w c*truncSquareExpectation l c y) at h
    rw [intervalIntegral.integral_add haInt hbInt,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    exact h
  · have hc0 : 0≤c := hc.1
    have hcv : truncSquareExpectation l c (a*x+b*y) ≤
      a*truncSquareExpectation l c x+b*truncSquareExpectation l c y :=
        (truncSquareExpectation_convex hl hc0).2 hx hy ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hcv (hpos c hc)
    change w c*truncSquareExpectation l c (a*x+b*y) ≤
      a*(w c*truncSquareExpectation l c x)+b*(w c*truncSquareExpectation l c y)
    linarith

theorem weightedTruncatedMean_fubini {l R : ℝ} {w : ℝ → ℝ}
    (hl : 0<l) (hR : 0≤R) (hw : Continuous w) (u : ℝ) :
    weightedTruncatedMean l R w u =
      (∫ y in -l..l, ∫ c in (0:ℝ)..R,
        w c*truncSquare c (Real.sqrt u-y))/(2*l) := by
  have hle : -l ≤ l := by linarith
  have hcont : Continuous (fun p : ℝ × ℝ =>
      w p.2*truncSquare p.2 (Real.sqrt u-p.1)) := by
    unfold truncSquare
    fun_prop
  have hprod : Integrable (fun p : ℝ × ℝ =>
      w p.2*truncSquare p.2 (Real.sqrt u-p.1))
      ((volume.restrict (Ioc (-l) l)).prod (volume.restrict (Ioc 0 R))) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold weightedTruncatedMean truncSquareExpectation
  simp_rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hR]
  have heq : ∀ c : ℝ, w c*((∫ y in Ioc (-l) l, truncSquare c (Real.sqrt u-y))/(2*l)) =
      (∫ y in Ioc (-l) l, w c*truncSquare c (Real.sqrt u-y))/(2*l) := by
    intro c
    rw [integral_const_mul]
    ring
  simp_rw [heq]
  rw [integral_div]
  congr 1
  exact (integral_integral_swap
    (f := fun y c : ℝ => w c*truncSquare c (Real.sqrt u-y)) hprod).symm

#print axioms weightedIntegrable
#print axioms weightedTruncatedMean_convex
#print axioms weightedTruncatedMean_fubini
end
end PowerDistance
