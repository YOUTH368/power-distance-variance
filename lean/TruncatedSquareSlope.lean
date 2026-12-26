/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
set_option warningAsError true
namespace PowerDistance
noncomputable section

/-- Derivative in the squared radius of the centered-interval average
of (|x|-c)_+^2, expressed at positive radius r. -/
def truncatedSquareSlope (l c r : ℝ) : ℝ :=
  ((max (r+l-c) 0)^2-(max (|r-l|-c) 0)^2)/(4*l*r)

/-- Initial region: both endpoints active if c≤l; both inactive otherwise. -/
theorem truncatedSlope_low {l c r : ℝ} (hl : 0<l) (hc : 0≤c) (hr : 0<r)
    (h : r≤|l-c|) : truncatedSquareSlope l c r = max (1-c/l) 0 := by
  unfold truncatedSquareSlope
  by_cases hcl : c≤l
  · rw [abs_of_nonneg (sub_nonneg.mpr hcl)] at h
    have hrl : r≤l := by linarith
    have hupper : 0≤r+l-c := by linarith
    have hlower : 0≤l-r-c := by linarith
    have hconst : 0≤1-c/l := sub_nonneg.mpr ((div_le_iff₀ hl).2 (by simpa using hcl))
    rw [abs_of_nonpos (sub_nonpos.mpr hrl)]
    rw [show -(r-l)-c=l-r-c by ring]
    rw [max_eq_left hupper,max_eq_left hlower,max_eq_left hconst]
    field_simp [ne_of_gt hl,ne_of_gt hr]
    ring
  · have hcl' : l≤c := le_of_not_ge hcl
    rw [abs_of_nonpos (sub_nonpos.mpr hcl')] at h
    have hupper : r+l-c≤0 := by linarith
    have hlow : |r-l|-c≤0 := by
      apply sub_nonpos.mpr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hconst : 1-c/l≤0 := sub_nonpos.mpr ((le_div_iff₀ hl).2 (by simpa using hcl'))
    rw [max_eq_right hupper,max_eq_right hlow,max_eq_right hconst]
    ring

/-- Transition region, only the upper endpoint is active. -/
theorem truncatedSlope_middle {l c r : ℝ} (_hl : 0<l) (_hr : 0<r)
    (h₁ : |l-c|≤r) (h₂ : r≤l+c) :
    truncatedSquareSlope l c r=(r+l-c)^2/(4*l*r) := by
  have hc₁ : l-c≤r := (le_abs_self (l-c)).trans h₁
  have hc₂ : -(l-c)≤r := (neg_le_abs (l-c)).trans h₁
  have hu : 0≤r+l-c := by linarith
  have hd : |r-l|-c≤0 := sub_nonpos.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  unfold truncatedSquareSlope
  rw [max_eq_left hu,max_eq_right hd]
  ring

/-- Last region: both endpoints active. -/
theorem truncatedSlope_high {l c r : ℝ} (hl : 0<l) (hc : 0≤c) (hr : 0<r)
    (h : l+c≤r) : truncatedSquareSlope l c r=1-c/r := by
  have hrl : l≤r := by linarith
  have hu : 0≤r+l-c := by linarith
  have hd : 0≤r-l-c := by linarith
  unfold truncatedSquareSlope
  rw [abs_of_nonneg (sub_nonneg.mpr hrl),max_eq_left hu,max_eq_left hd]
  field_simp [ne_of_gt hl,ne_of_gt hr]
  ring

/-- On its middle region the comparison follows from
(s-r)*(r*s-(l-c)^2)≥0. -/
theorem truncatedSlope_middle_mono {l c r s : ℝ} (hl : 0<l) (hr : 0<r)
    (hrs : r≤s) (h₁ : |l-c|≤r) (h₂ : s≤l+c) :
    truncatedSquareSlope l c r≤truncatedSquareSlope l c s := by
  have hs : 0<s := hr.trans_le hrs
  rw [truncatedSlope_middle hl hr h₁ (hrs.trans h₂),
      truncatedSlope_middle hl hs (h₁.trans hrs) h₂]
  apply (div_le_div_iff₀ (by positivity : 0<4*l*r) (by positivity : 0<4*l*s)).2
  have hprod : |l-c| * |l-c|≤r*s := mul_le_mul h₁ (h₁.trans hrs) (abs_nonneg _) hr.le
  have hp : (l-c)^2≤r*s := by nlinarith [sq_abs (l-c)]
  have he : 0≤(4*l)*((s-r)*(r*s-(l-c)^2)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hp))
  nlinarith only [he]

theorem truncatedSlope_high_mono {l c r s : ℝ} (hl : 0<l) (hc : 0≤c)
    (hr : 0<r) (hrs : r≤s) (h : l+c≤r) :
    truncatedSquareSlope l c r≤truncatedSquareSlope l c s := by
  have hs : 0<s := hr.trans_le hrs
  rw [truncatedSlope_high hl hc hr h,truncatedSlope_high hl hc hs (h.trans hrs)]
  have hdiv := div_le_div_of_nonneg_left hc hr hrs
  linarith

/-- The exact truncated-square interval derivative is globally nondecreasing
on positive radii. This scalar endpoint does not yet state the actual
integral identity or interval convexity. -/
theorem truncatedSlope_mono {l c r s : ℝ} (hl : 0<l) (hc : 0≤c)
    (hr : 0<r) (hrs : r≤s) : truncatedSquareSlope l c r≤truncatedSquareSlope l c s := by
  let a := |l-c|
  let b := l+c
  have hs : 0<s := hr.trans_le hrs
  have hb : 0<b := add_pos_of_pos_of_nonneg hl hc
  have hab : a≤b := abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  by_cases hra : r≤a
  · by_cases hsa : s≤a
    · rw [truncatedSlope_low hl hc hr hra,truncatedSlope_low hl hc hs hsa]
    · have ha : 0<a := hr.trans_le hra
      have hsr : a≤s := le_of_not_ge hsa
      have hlow : truncatedSquareSlope l c r=truncatedSquareSlope l c a := by
        rw [truncatedSlope_low hl hc hr hra,truncatedSlope_low hl hc ha (le_refl a)]
      rw [hlow]
      by_cases hsb : s≤b
      · exact truncatedSlope_middle_mono hl ha hsr (le_refl a) hsb
      · exact (truncatedSlope_middle_mono hl ha hab (le_refl a) (le_refl b)).trans
          (truncatedSlope_high_mono hl hc hb (le_of_not_ge hsb) (le_refl b))
  · have har : a≤r := le_of_not_ge hra
    by_cases hrb : r≤b
    · by_cases hsb : s≤b
      · exact truncatedSlope_middle_mono hl hr hrs har hsb
      · exact (truncatedSlope_middle_mono hl hr hrb har (le_refl b)).trans
          (truncatedSlope_high_mono hl hc hb (le_of_not_ge hsb) (le_refl b))
    · exact truncatedSlope_high_mono hl hc hr hrs (le_of_not_ge hrb)

#print axioms truncatedSlope_low
#print axioms truncatedSlope_middle
#print axioms truncatedSlope_high
#print axioms truncatedSlope_middle_mono
#print axioms truncatedSlope_high_mono
#print axioms truncatedSlope_mono
end
end PowerDistance
