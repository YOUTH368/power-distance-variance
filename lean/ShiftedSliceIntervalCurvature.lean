/- SPDX-License-Identifier: MIT -/
import ShiftedMixedSliceSign
import EvenIntervalCurvature
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Set

/-- The actual centered interval average of the low shifted observable is
concave in squared radius, for every strictly positive transverse squared
distance C. The shift a may be zero. -/
theorem shiftedSlice_interval_concave {a C p l : ℝ}
    (ha : 0≤a) (hC : 0<C) (hp : 1/2≤p) (hp' : p≤1) (hl : 0<l) :
    ConcaveOn ℝ (Ici 0) (centeredIntervalMean l (shiftedSlice a (a+C) p)) :=
  even_interval_concave_of_third_nonpos
    (shiftedSlice_smooth (by linarith) a p) (shiftedSlice_even a (a+C) p)
    (fun x hx => shiftedSlice_third_nonpos (by linarith) (by linarith) hp' hx a) hl

/-- Actual centered-interval average of the mixed shifted product is convex
in squared radius. No analytic curvature/derivative premise remains. -/
theorem mixedSlice_interval_convex {a b C p q l : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hC : 0<C) (hp : 1/2≤p) (hp' : p≤1)
    (hq : 1/2≤q) (hq' : q≤1) (hl : 0<l) :
    ConvexOn ℝ (Ici 0) (centeredIntervalMean l
      (fun y => shiftedSlice a (a+C) p y*shiftedSlice b (b+C) q y)) := by
  have hf := shiftedSlice_smooth (by linarith : 0<a+C) a p
  have hg := shiftedSlice_smooth (by linarith : 0<b+C) b q
  have he : Function.Even (fun y => shiftedSlice a (a+C) p y*shiftedSlice b (b+C) q y) := by
    intro x
    change shiftedSlice a (a+C) p (-x)*shiftedSlice b (b+C) q (-x) =
      shiftedSlice a (a+C) p x*shiftedSlice b (b+C) q x
    rw [shiftedSlice_even a (a+C) p x,shiftedSlice_even b (b+C) q x]
  exact even_interval_convex_of_third_nonneg (hf.mul hg) he
    (even_first_derivative_zero he)
    (fun x hx => mixedSlice_third_nonneg ha hb hC (by linarith) hp' (by linarith) hq' hx) hl

#print axioms shiftedSlice_interval_concave
#print axioms mixedSlice_interval_convex

end
end PowerDistance
