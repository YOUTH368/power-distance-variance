/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

def truncCube (x : ℝ) : ℝ := (max x 0)^3

theorem truncCube_hasDerivAt (x : ℝ) :
    HasDerivAt truncCube (3*(max x 0)^2) x := by
  have hfun : truncCube = fun y : ℝ => (|y|^3+y^3)/2 := by
    funext y
    unfold truncCube
    by_cases hy : 0≤y
    · rw [abs_of_nonneg hy,max_eq_left hy]; ring
    · have h : y≤0 := le_of_not_ge hy
      rw [abs_of_nonpos h,max_eq_right h]; ring
  have habs := hasDerivAt_abs_rpow x (p := 3) (by norm_num)
  have hfunabs : (fun y : ℝ => |y| ^ (3:ℝ)) = (fun y : ℝ => |y| ^ (3:ℕ)) := by
    funext y
    exact Real.rpow_natCast |y| 3
  rw [hfunabs,show (3:ℝ)-2=1 by norm_num,Real.rpow_one] at habs
  have hp := (hasDerivAt_id x).pow 3
  have hd := (habs.add hp).div_const 2
  have hval : 3*(max x 0)^2 = (3 * |x| * x + 3*x^2)/2 := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx,max_eq_left hx]; ring
    · have h : x≤0 := le_of_not_ge hx
      rw [abs_of_nonpos h,max_eq_right h]; ring
  rw [hfun,hval]
  simpa only [Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat, Nat.reduceSub, mul_one] using hd

def truncSquare (c x : ℝ) : ℝ := (max (|x|-c) 0)^2

def truncSquarePrimitive (c x : ℝ) : ℝ :=
  (truncCube (x-c)-truncCube (-x-c))/3

theorem truncSquarePrimitive_hasDerivAt {c : ℝ} (hc : 0≤c) (x : ℝ) :
    HasDerivAt (truncSquarePrimitive c) (truncSquare c x) x := by
  have h1 := (truncCube_hasDerivAt (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have h2 := (truncCube_hasDerivAt (-x-c)).comp x ((hasDerivAt_id x).neg.sub_const c)
  have hd := (h1.sub h2).div_const 3
  have hval : truncSquare c x = (3*(max (x-c) 0)^2*1-3*(max (-x-c) 0)^2*(-1))/3 := by
    unfold truncSquare
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx, max_eq_right (by linarith : -x-c≤0)]
      ring
    · have h : x≤0 := le_of_not_ge hx
      rw [abs_of_nonpos h,max_eq_right (by linarith : x-c≤0)]
      ring
  rw [hval]
  exact hd

theorem integral_truncSquare {c : ℝ} (hc : 0≤c) (a b : ℝ) :
    (∫ x in a..b, truncSquare c x) =
      truncSquarePrimitive c b-truncSquarePrimitive c a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun x _ => truncSquarePrimitive_hasDerivAt hc x
  · apply Continuous.intervalIntegrable
    unfold truncSquare
    fun_prop

#print axioms truncCube_hasDerivAt
#print axioms truncSquarePrimitive_hasDerivAt
#print axioms integral_truncSquare
end
end PowerDistance
