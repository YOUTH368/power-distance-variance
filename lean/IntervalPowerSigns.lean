/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Real Set

/-- Dimensionless numerator of the derivative of the squared-radius
slope outside a uniform interval (v=q−1, x=a/r). -/
def exteriorNumerator (v x : ℝ) : ℝ :=
  (1+x)^v * (v-x) - (1-x)^v * (v+x)

/-- No transcendental comparison needed: for v≤1 the base ratio
raised to v is at most the base ratio itself. -/
theorem exteriorNumerator_nonpos {v x : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    exteriorNumerator v x ≤ 0 := by
  unfold exteriorNumerator
  have hpos : 0 < 1-x := by linarith
  have hA : 0 ≤ 1+x := by linarith
  have hpowB : 0 < (1-x)^v := Real.rpow_pos_of_pos hpos _
  have hpowA : 0 ≤ (1+x)^v := Real.rpow_nonneg hA _
  by_cases hneg : v-x ≤ 0
  · have hL := mul_nonpos_of_nonneg_of_nonpos hpowA hneg
    have hR := mul_nonneg hpowB.le (show 0 ≤ v+x by linarith)
    linarith
  · have hvx : 0 ≤ v-x := le_of_lt (lt_of_not_ge hneg)
    have hratio : 1 ≤ (1+x)/(1-x) := (le_div_iff₀ hpos).mpr (by linarith)
    have hpow := Real.rpow_le_self_of_one_le hratio hv1
    rw [Real.div_rpow hA hpos.le] at hpow
    have hp := (div_le_iff₀ hpowB).mp hpow
    have hcross : ((1+x)/(1-x))*(v-x) ≤ v+x := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hv1)])
    have h := calc
      (1+x)^v*(v-x) ≤ ((1+x)/(1-x))*(1-x)^v*(v-x) :=
        mul_le_mul_of_nonneg_right hp hvx
      _ = (1-x)^v*(((1+x)/(1-x))*(v-x)) := by ring
      _ ≤ (1-x)^v*(v+x) := mul_le_mul_of_nonneg_left hcross hpowB.le
    linarith

/-- The same exterior derivative numerator is nonnegative for v≥1. -/
theorem exteriorNumerator_nonneg {v x : ℝ}
    (hv : 1 ≤ v) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ exteriorNumerator v x := by
  unfold exteriorNumerator
  have hpos : 0 < 1-x := by linarith
  have hA : 0 ≤ 1+x := by linarith
  have hpowB : 0 < (1-x)^v := Real.rpow_pos_of_pos hpos _
  have hvx : 0 ≤ v-x := by linarith
  have hratio : 1 ≤ (1+x)/(1-x) := (le_div_iff₀ hpos).mpr (by linarith)
  have hpow := Real.self_le_rpow_of_one_le hratio hv
  rw [Real.div_rpow hA hpos.le] at hpow
  have hp := (le_div_iff₀ hpowB).mp hpow
  have hcross : v+x ≤ ((1+x)/(1-x))*(v-x) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hpos).mpr (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hv)])
  have h := calc
    (1-x)^v*(v+x) ≤ (1-x)^v*(((1+x)/(1-x))*(v-x)) :=
      mul_le_mul_of_nonneg_left hcross hpowB.le
    _ = ((1+x)/(1-x))*(1-x)^v*(v-x) := by ring
    _ ≤ (1+x)^v*(v-x) := mul_le_mul_of_nonneg_right hp hvx
  linarith

/-- General symmetric dilation decreases the average of a concave
function on the nonnegative half-line, preserving the midpoint. -/
theorem symmetric_dilation_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {a s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hra : r ≤ a) :
    f (a+r)+f (a-r) ≤ f (a+s)+f (a-s) := by
  by_cases hr : r=0
  · have hsz : s=0 := by linarith
    subst r;subst s;exact le_rfl
  have hrp : 0 < r := by have : 0 ≤ r := hs.trans hsr; exact lt_of_le_of_ne this (Ne.symm hr)
  let α : ℝ := (1+s/r)/2
  let β : ℝ := (1-s/r)/2
  have hrat0 : 0 ≤ s/r := div_nonneg hs hrp.le
  have hrat1 : s/r ≤ 1 := (div_le_iff₀ hrp).mpr (by simpa using hsr)
  have ha : 0 ≤ α := by dsimp [α]; linarith
  have hb : 0 ≤ β := by dsimp [β]; linarith
  have hab : α+β=1 := by dsimp [α,β]; ring
  have hx : a+r ∈ Ici (0:ℝ) := by simp; linarith
  have hy : a-r ∈ Ici (0:ℝ) := by simp; linarith
  have hplus : α*(a+r)+β*(a-r)=a+s := by
    dsimp [α,β]; field_simp [hr]; ring
  have hminus : β*(a+r)+α*(a-r)=a-s := by
    dsimp [α,β]; field_simp [hr]; ring
  have h1 := hf.2 hx hy ha hb hab
  have h2 := hf.2 hx hy hb ha (by linarith : β+α=1)
  simp only [smul_eq_mul] at h1 h2
  rw [hplus] at h1
  rw [hminus] at h2
  calc
    f (a+r)+f (a-r) =
        (α*f (a+r)+β*f (a-r))+(β*f (a+r)+α*f (a-r)) := by
      calc
        _ = (α+β)*(f (a+r)+f (a-r)) := by rw [hab,one_mul]
        _ = _ := by ring
    _ ≤ f (a+s)+f (a-s) := add_le_add h1 h2

/-- The reverse symmetric-dilation comparison for convex functions. -/
theorem symmetric_dilation_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hra : r ≤ a) :
    f (a+s)+f (a-s) ≤ f (a+r)+f (a-r) := by
  have h := symmetric_dilation_concave hf.neg hs hsr hra
  simp only [Pi.neg_apply] at h
  linarith

theorem symmetric_rpow_nonincreasing {v a s r : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s) (hsr : s ≤ r) (hra : r ≤ a) :
    (a+r)^v+(a-r)^v ≤ (a+s)^v+(a-s)^v :=
  symmetric_dilation_concave (Real.concaveOn_rpow hv0 hv1) hs hsr hra

theorem symmetric_rpow_nondecreasing {v a s r : ℝ}
    (hv : 1 ≤ v) (hs : 0 ≤ s) (hsr : s ≤ r) (hra : r ≤ a) :
    (a+s)^v+(a-s)^v ≤ (a+r)^v+(a-r)^v :=
  symmetric_dilation_convex (convexOn_rpow hv) hs hsr hra

#print axioms exteriorNumerator_nonpos
#print axioms exteriorNumerator_nonneg
#print axioms symmetric_dilation_concave
#print axioms symmetric_dilation_convex
#print axioms symmetric_rpow_nonincreasing
#print axioms symmetric_rpow_nondecreasing
end PowerDistance
