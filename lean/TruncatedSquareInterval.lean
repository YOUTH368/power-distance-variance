/- SPDX-License-Identifier: MIT -/
import TruncatedSquareSlope
import TruncatedSquarePrimitive
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

def truncSquarePotential (l c u : ℝ) : ℝ :=
  (truncSquarePrimitive c (Real.sqrt u+l)-truncSquarePrimitive c (Real.sqrt u-l))/(2*l)

def truncSquareExpectation (l c u : ℝ) : ℝ :=
  (∫ y in -l..l, truncSquare c (Real.sqrt u-y))/(2*l)

theorem truncSquarePotential_eq_expectation {l c u : ℝ} (hc : 0≤c) :
    truncSquarePotential l c u = truncSquareExpectation l c u := by
  unfold truncSquarePotential truncSquareExpectation
  rw [intervalIntegral.integral_comp_sub_left, integral_truncSquare hc]
  simp only [sub_neg_eq_add]

theorem truncSquarePotential_hasDerivAt {l c u : ℝ} (hl : 0<l) (hc : 0≤c) (hu : 0<u) :
    HasDerivAt (truncSquarePotential l c) (truncatedSquareSlope l c (Real.sqrt u)) u := by
  have hr : 0<Real.sqrt u := Real.sqrt_pos.2 hu
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have hp := (truncSquarePrimitive_hasDerivAt hc (Real.sqrt u+l)).comp u (hs.add_const l)
  have hm := (truncSquarePrimitive_hasDerivAt hc (Real.sqrt u-l)).comp u (hs.sub_const l)
  have h := (hp.sub hm).div_const (2*l)
  have hE : truncatedSquareSlope l c (Real.sqrt u) =
    (truncSquare c (Real.sqrt u+l)*(1/(2*Real.sqrt u)) -
      truncSquare c (Real.sqrt u-l)*(1/(2*Real.sqrt u)))/(2*l) := by
    unfold truncSquare truncatedSquareSlope
    rw [abs_of_pos (add_pos hr hl)]
    field_simp [hl.ne',hr.ne']
    ring
  rw [hE]
  exact h

theorem truncSquarePotential_continuous {l c : ℝ} (hc : 0≤c) :
    Continuous (truncSquarePotential l c) := by
  have h : Continuous (truncSquarePrimitive c) :=
    continuous_iff_continuousAt.mpr (fun x => (truncSquarePrimitive_hasDerivAt hc x).continuousAt)
  exact ((h.comp (Real.continuous_sqrt.add continuous_const)).sub
    (h.comp (Real.continuous_sqrt.sub continuous_const))).div_const _

theorem truncSquareExpectation_convex {l c : ℝ} (hl : 0<l) (hc : 0≤c) :
    ConvexOn ℝ (Ici 0) (truncSquareExpectation l c) := by
  have h : truncSquarePotential l c = truncSquareExpectation l c :=
    funext (fun _ => truncSquarePotential_eq_expectation hc)
  rw [←h]
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (truncSquarePotential_continuous hc).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact (truncSquarePotential_hasDerivAt hl hc hu).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(truncSquarePotential_hasDerivAt hl hc hx).deriv,
      (truncSquarePotential_hasDerivAt hl hc hy).deriv]
    exact truncatedSlope_mono hl hc (Real.sqrt_pos.2 hx) (Real.sqrt_le_sqrt hxy)

#print axioms truncSquarePotential_eq_expectation
#print axioms truncSquarePotential_hasDerivAt
#print axioms truncSquarePotential_continuous
#print axioms truncSquareExpectation_convex
end
end PowerDistance
