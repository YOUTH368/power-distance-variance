/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
namespace PowerDistance
open Real Set

/-- Strictly increasing derivative factor in the squared distance.
The proof multiplies two nonnegative increasing factors. -/
theorem shifted_scale_derivative_factor_lt {a m s x y : ℝ}
    (ha : 0≤a) (hm : 0<m) (hs : 0<s) (hx : 0<x) (hxy : x<y) :
    x*(a+m*x)^(s-1) < y*(a+m*y)^(s-1) := by
  have hy : 0<y := hx.trans hxy
  have hAx : 0<a+m*x := add_pos_of_nonneg_of_pos ha (mul_pos hm hx)
  have hAy : 0<a+m*y := add_pos_of_nonneg_of_pos ha (mul_pos hm hy)
  have hratio : x/(a+m*x) ≤ y/(a+m*y) := by
    apply (div_le_div_iff₀ hAx hAy).mpr
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hxy.le)]
  have hp : (a+m*x)^s < (a+m*y)^s :=
    Real.rpow_lt_rpow hAx.le (add_lt_add_right (mul_lt_mul_of_pos_left hxy hm) a) hs
  rw [Real.rpow_sub_one hAx.ne',Real.rpow_sub_one hAy.ne']
  calc
    x*((a+m*x)^s/(a+m*x)) = (x/(a+m*x))*(a+m*x)^s := by ring
    _ < (x/(a+m*x))*(a+m*y)^s := mul_lt_mul_of_pos_left hp (div_pos hx hAx)
    _ ≤ (y/(a+m*y))*(a+m*y)^s := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hAy.le _)
    _ = y*((a+m*y)^s/(a+m*y)) := by ring

/-- Strict growth of shifted positive-power increments as a function of
positive squared scale. Includes the zero-distance case even at a=0. -/
theorem shifted_scale_increment_strictMono {a s x y : ℝ}
    (ha : 0≤a) (hs : 0<s) (hx : 0≤x) (hxy : x<y) :
    StrictMonoOn (fun m : ℝ => (a+m*y)^s-(a+m*x)^s) (Ioi 0) := by
  have hy : 0<y := hx.trans_lt hxy
  have hc (t : ℝ) : Continuous (fun m:ℝ => (a+m*t)^s) :=
    (Real.continuous_rpow_const hs.le).comp (continuous_const.add (continuous_id.mul continuous_const))
  by_cases hx0 : x=0
  · subst x
    intro m hm n hn hmn
    change (a+m*y)^s-(a+m*0)^s < (a+n*y)^s-(a+n*0)^s
    simp only [mul_zero,add_zero,sub_lt_sub_iff_right]
    exact Real.rpow_lt_rpow (add_nonneg ha (mul_nonneg hm.le hy.le))
      (add_lt_add_right (mul_lt_mul_of_pos_right hmn hy) a) hs
  · have hx' : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) ((hc y).sub (hc x)).continuousOn
    intro m hm
    rw [interior_Ioi] at hm
    have hAx : 0<a+m*x := add_pos_of_nonneg_of_pos ha (mul_pos hm hx')
    have hAy : 0<a+m*y := add_pos_of_nonneg_of_pos ha (mul_pos hm hy)
    have hD (t : ℝ) (ht : 0<a+m*t) :
        HasDerivAt (fun n:ℝ => (a+n*t)^s) (s*(a+m*t)^(s-1)*t) m := by
      have hlin : HasDerivAt (fun n:ℝ => a+n*t) t m := by
        simpa only [one_mul,id_eq] using ((hasDerivAt_id m).mul_const t).const_add a
      exact (Real.hasDerivAt_rpow_const (p:=s) (Or.inl ht.ne')).comp m hlin
    rw [((hD y hAy).sub (hD x hAx)).deriv]
    have hh := shifted_scale_derivative_factor_lt ha hm hs hx' hxy
    have hh' := mul_lt_mul_of_pos_left hh hs
    linarith only [hh',show s*(a+m*y)^(s-1)*y=s*(y*(a+m*y)^(s-1)) by ring,
      show s*(a+m*x)^(s-1)*x=s*(x*(a+m*x)^(s-1)) by ring]

theorem shifted_scale_increment_pos {a s x y m : ℝ}
    (ha : 0≤a) (hs : 0<s) (hx : 0≤x) (hxy : x<y) (hm : 0<m) :
    0 < (a+m*y)^s-(a+m*x)^s :=
  sub_pos.mpr (Real.rpow_lt_rpow (add_nonneg ha (mul_nonneg hm.le hx))
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy hm) a) hs)

/-- Product increment of two shifted observables strictly increases in
scale. Shifts and positive exponents may be distinct. -/
theorem shifted_scale_product_increment_strictMono {a b s t x y : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hs : 0<s) (ht : 0<t) (hx : 0≤x) (hxy : x<y) :
    StrictMonoOn (fun m : ℝ => ((a+m*y)^s-(a+m*x)^s)*((b+m*y)^t-(b+m*x)^t)) (Ioi 0) := by
  intro m hm n hn hmn
  have hA := shifted_scale_increment_strictMono ha hs hx hxy hm hn hmn
  have hB := shifted_scale_increment_strictMono hb ht hx hxy hm hn hmn
  have hAp := shifted_scale_increment_pos ha hs hx hxy hm
  have hBpn := shifted_scale_increment_pos hb ht hx hxy hn
  change ((a+m*y)^s-(a+m*x)^s)*((b+m*y)^t-(b+m*x)^t) <
    ((a+n*y)^s-(a+n*x)^s)*((b+n*y)^t-(b+n*x)^t)
  exact (mul_lt_mul_of_pos_left hB hAp).trans
    (mul_lt_mul_of_pos_right hA hBpn)

#print axioms shifted_scale_derivative_factor_lt
#print axioms shifted_scale_increment_strictMono
#print axioms shifted_scale_increment_pos
#print axioms shifted_scale_product_increment_strictMono
end PowerDistance
