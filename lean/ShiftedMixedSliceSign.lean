/- SPDX-License-Identifier: MIT -/
import ShiftedSliceDerivatives
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option warningAsError true
namespace PowerDistance
noncomputable section

theorem shiftedSlice_smooth {b : ℝ} (hb : 0<b) (a p : ℝ) :
    ContDiff ℝ 3 (shiftedSlice a b p) := by
  have hc : ContDiff ℝ 3 (sliceQuad b) := by unfold sliceQuad; fun_prop
  exact (hc.rpow_const_of_ne (fun x => (sliceQuad_pos hb x).ne') : ContDiff ℝ 3
    (fun x => sliceQuad b x ^ p)).sub contDiff_const

theorem shiftedSlice_even (a b p : ℝ) : Function.Even (shiftedSlice a b p) := by
  intro x
  simp only [shiftedSlice,sliceQuad,neg_sq]

theorem shiftedSlice_iteratedDeriv_one {b : ℝ} (hb : 0<b) (a p : ℝ) :
    iteratedDeriv 1 (shiftedSlice a b p)=shiftedD1 b p := by
  rw [iteratedDeriv_one]
  exact funext fun x => (shiftedSlice_hasDerivAt hb a p x).deriv

theorem shiftedSlice_iteratedDeriv_two {b : ℝ} (hb : 0<b) (a p : ℝ) :
    iteratedDeriv 2 (shiftedSlice a b p)=shiftedD2 b p := by
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,shiftedSlice_iteratedDeriv_one hb]
  exact funext fun x => (shiftedD1_hasDerivAt hb p x).deriv

theorem shiftedD2_nonneg {b p x : ℝ} (hb : 0<b) (hp : 0≤2*p-1) :
    0≤shiftedD2 b p x := by
  rw [shiftedD2_factored hb]
  have hp0 : 0≤p := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) hp0)
    (Real.rpow_nonneg (sliceQuad_pos hb x).le _))
    (add_nonneg hb.le (mul_nonneg hp (sq_nonneg x)))

-- With the common baseline z=C+x², the shifted subtraction is bounded by z B^(q-1).
theorem shiftedSlice_le_common {a C q x : ℝ} (ha : 0≤a) (hC : 0<C)
    (_hq1 : 0<q) (hq2 : q≤1) :
    shiftedSlice a (a+C) q x ≤ (C+x^2)*sliceQuad (a+C) x^(q-1) := by
  have hB : 0<sliceQuad (a+C) x := sliceQuad_pos (by linarith) x
  have hBpow := Real.rpow_add hB (q-1) 1
  rw [show q-1+1=q by ring,Real.rpow_one] at hBpow
  have hA : a*sliceQuad (a+C) x^(q-1) ≤ a^q := by
    rcases eq_or_lt_of_le ha with h | hap
    · rw [←h,zero_mul]
      exact Real.rpow_nonneg (by norm_num) _
    · have hAB : a≤sliceQuad (a+C) x := by unfold sliceQuad; nlinarith [sq_nonneg x]
      have h := Real.rpow_le_rpow_of_nonpos hap hAB (show q-1≤0 by linarith)
      have hm := mul_le_mul_of_nonneg_left h ha
      have he := Real.rpow_add hap (q-1) 1
      rw [show q-1+1=q by ring,Real.rpow_one] at he
      rw [he,mul_comm (a^(q-1)) a]
      exact hm
  unfold shiftedSlice
  rw [hBpow]
  have he : sliceQuad (a+C) x = a+(C+x^2) := by unfold sliceQuad; ring
  rw [he] -- only in first and second factor; align hA below
  rw [he] at hA
  nlinarith only [hA]

-- The third derivative magnitude is controlled by 3*x*second derivative.
theorem shiftedD3_control {a C p x : ℝ} (ha : 0≤a) (hC : 0<C)
    (hp : 0≤2*p-1) (hp' : p≤1) (hx : 0≤x) :
    (C+x^2)*(-shiftedD3 (a+C) p x) ≤ 3*x*shiftedD2 (a+C) p x := by
  have hb : 0<a+C := by linarith
  have hq : 0<sliceQuad (a+C) x := sliceQuad_pos hb x
  have hp0 : 0≤p := by linarith
  have hneg : 0≤-shiftedD3 (a+C) p x := by
    have h := shiftedSlice_third_nonpos hb hp hp' hx a
    rw [shiftedSlice_iteratedDeriv_three hb] at h
    linarith
  have hCq : C+x^2≤sliceQuad (a+C) x := by unfold sliceQuad; linarith
  have hpow := Real.rpow_add hq (p-3) 1
  rw [show p-3+1=p-2 by ring,Real.rpow_one,mul_comm] at hpow
  have hpoly : 4*(1-p)*(3*(a+C)+(2*p-1)*x^2) ≤
      6*((a+C)+(2*p-1)*x^2) := by
    have hn : 0≤(2*p-1)*x^2 := by positivity
    calc
      _ ≤ 2*(3*(a+C)+(2*p-1)*x^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by linarith
  calc
    _ ≤ sliceQuad (a+C) x*(-shiftedD3 (a+C) p x) :=
      mul_le_mul_of_nonneg_right hCq hneg
    _ = (p*x)*(sliceQuad (a+C) x*sliceQuad (a+C) x^(p-3))*
      (4*(1-p)*(3*(a+C)+(2*p-1)*x^2)) := by
      rw [shiftedD3_factored hb]; ring
    _ = (p*x)*sliceQuad (a+C) x^(p-2)*
      (4*(1-p)*(3*(a+C)+(2*p-1)*x^2)) := by rw [←hpow]
    _ ≤ (p*x)*sliceQuad (a+C) x^(p-2)*
      (6*((a+C)+(2*p-1)*x^2)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by rw [shiftedD2_factored hb]; ring

theorem mixedSlice_third_pair_nonneg {a b C p q x : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hC : 0<C)
    (hp : 0≤2*p-1) (hp' : p≤1) (hq : 0≤2*q-1) (hq' : q≤1)
    (hx : 0≤x) :
    0≤shiftedD3 (a+C) p x*shiftedSlice b (b+C) q x+
      3*shiftedD2 (a+C) p x*shiftedD1 (b+C) q x := by
  have hpos : 0<a+C := by linarith
  have hneg : 0≤-shiftedD3 (a+C) p x := by
    have h := shiftedSlice_third_nonpos hpos hp hp' hx a
    rw [shiftedSlice_iteratedDeriv_three hpos] at h
    linarith
  have hD2 := shiftedD2_nonneg (x:=x) hpos hp
  have hk : 0≤sliceQuad (b+C) x^(q-1) :=
    Real.rpow_nonneg (sliceQuad_pos (by linarith : 0<b+C) x).le _
  have hq0 : 0<q := by linarith
  have hcontrol := shiftedD3_control ha hC hp hp' hx
  have he : (-shiftedD3 (a+C) p x)*shiftedSlice b (b+C) q x ≤
      3*shiftedD2 (a+C) p x*shiftedD1 (b+C) q x := by
    calc
      _ ≤ (-shiftedD3 (a+C) p x)*((C+x^2)*sliceQuad (b+C) x^(q-1)) :=
        mul_le_mul_of_nonneg_left (shiftedSlice_le_common hb hC hq0 hq') hneg
      _ = ((C+x^2)*(-shiftedD3 (a+C) p x))*sliceQuad (b+C) x^(q-1) := by ring
      _ ≤ (3*x*shiftedD2 (a+C) p x)*sliceQuad (b+C) x^(q-1) :=
        mul_le_mul_of_nonneg_right hcontrol hk
      _ = (3*x*shiftedD2 (a+C) p x*sliceQuad (b+C) x^(q-1))*1 := by ring
      _ ≤ (3*x*shiftedD2 (a+C) p x*sliceQuad (b+C) x^(q-1))*(2*q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by unfold shiftedD1; ring
  linarith

theorem mixedSlice_third_formula {a b C p q x : ℝ} (hA : 0<a+C) (hB : 0<b+C) :
    iteratedDeriv 3 (fun y => shiftedSlice a (a+C) p y*shiftedSlice b (b+C) q y) x =
      shiftedD3 (a+C) p x*shiftedSlice b (b+C) q x+
      3*shiftedD2 (a+C) p x*shiftedD1 (b+C) q x+
      3*shiftedD1 (a+C) p x*shiftedD2 (b+C) q x+
      shiftedSlice a (a+C) p x*shiftedD3 (b+C) q x := by
  have hf := shiftedSlice_smooth hA a p
  have hg := shiftedSlice_smooth hB b q
  rw [iteratedDeriv_fun_mul (n:=3) hf.contDiffAt hg.contDiffAt]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,shiftedSlice_iteratedDeriv_one hA,
    shiftedSlice_iteratedDeriv_one hB,shiftedSlice_iteratedDeriv_two hA,
    shiftedSlice_iteratedDeriv_two hB,shiftedSlice_iteratedDeriv_three hA,
    shiftedSlice_iteratedDeriv_three hB]
  ring

theorem mixedSlice_third_nonneg {a b C p q x : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hC : 0<C)
    (hp : 0≤2*p-1) (hp' : p≤1) (hq : 0≤2*q-1) (hq' : q≤1)
    (hx : 0≤x) :
    0 ≤ iteratedDeriv 3 (fun y => shiftedSlice a (a+C) p y*shiftedSlice b (b+C) q y) x := by
  rw [mixedSlice_third_formula (by linarith : 0<a+C) (by linarith : 0<b+C)]
  have h1 := mixedSlice_third_pair_nonneg ha hb hC hp hp' hq hq' hx
  have h2 := mixedSlice_third_pair_nonneg hb ha hC hq hq' hp hp' hx
  nlinarith only [h1,h2]

#print axioms shiftedSlice_smooth
#print axioms shiftedSlice_even
#print axioms shiftedSlice_iteratedDeriv_one
#print axioms shiftedSlice_iteratedDeriv_two
#print axioms shiftedD2_nonneg
#print axioms shiftedSlice_le_common
#print axioms shiftedD3_control
#print axioms mixedSlice_third_pair_nonneg
#print axioms mixedSlice_third_formula
#print axioms mixedSlice_third_nonneg
end
end PowerDistance
