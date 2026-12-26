/- SPDX-License-Identifier: MIT -/
import EvenTruncatedTaylor
import WeightedTruncatedMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
open MeasureTheory Set
namespace PowerDistance
noncomputable section

theorem centeredIntervalMean_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (he : Function.Even f) (hz : iteratedDeriv 1 f 0 = 0)
    {l R u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (hR : Real.sqrt u+l ≤ R) :
    centeredIntervalMean l f u =
      f 0 + iteratedDeriv 2 f 0/2*(u+l^2/3) +
      weightedTruncatedMean l R (fun c => iteratedDeriv 3 f c/2) u := by
  let w : ℝ → ℝ := fun c => iteratedDeriv 3 f c/2
  let A : ℝ := f 0
  let B : ℝ := iteratedDeriv 2 f 0/2
  let J : ℝ → ℝ := fun y => ∫ c in (0:ℝ)..R, w c*truncSquare c (Real.sqrt u-y)
  have hR0 : 0≤R := by linarith [Real.sqrt_nonneg u]
  have hw : Continuous w := (hf.continuous_iteratedDeriv' 3).div_const _
  have hle : -l ≤ l := by linarith
  have hEq : ∀ y ∈ uIcc (-l) l, f (Real.sqrt u-y) =
      A+B*(Real.sqrt u-y)^2+J y := by
    intro y hy
    rw [uIcc_of_le hle] at hy
    have hyabs : |y|≤l := abs_le.mpr hy
    have hxR : |Real.sqrt u-y|≤R := by
      calc
        _ ≤ |Real.sqrt u|+|y| := by
          simpa [sub_eq_add_neg] using abs_add_le (Real.sqrt u) (-y)
        _ ≤ Real.sqrt u+l := by rw [abs_of_nonneg (Real.sqrt_nonneg u)]; linarith
        _ ≤ R := hR
    have ht := even_truncated_taylor hf he hz hxR
    unfold A B J w
    rw [ht]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro c _
      ring
  have hContJ : ContinuousOn J (uIcc (-l) l) := by
    have hC : Continuous (fun y => f (Real.sqrt u-y) - (A+B*(Real.sqrt u-y)^2)) :=
      (hf.continuous.comp (continuous_const.sub continuous_id)).sub (by fun_prop)
    apply hC.continuousOn.congr
    intro y hy
    change J y = f (Real.sqrt u-y) - (A+B*(Real.sqrt u-y)^2)
    rw [hEq y hy]
    ring
  have hJInt : IntervalIntegrable J volume (-l) l := hContJ.intervalIntegrable
  have hPInt : IntervalIntegrable (fun y => A+B*(Real.sqrt u-y)^2) volume (-l) l :=
    (by fun_prop : Continuous (fun y : ℝ => A+B*(Real.sqrt u-y)^2)).intervalIntegrable _ _
  have hInt : (∫ y in -l..l, f (Real.sqrt u-y)) =
      ∫ y in -l..l, A+B*(Real.sqrt u-y)^2+J y := intervalIntegral.integral_congr hEq
  have hQ : (∫ y in -l..l, (Real.sqrt u-y)^2) = (2*l)*(u+l^2/3) := by
    have hShift := intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^2)
      (a := -l) (b := l) (Real.sqrt u)
    change (∫ y in -l..l, (Real.sqrt u-y)^2) =
      ∫ z in Real.sqrt u-l..Real.sqrt u-(-l), z^2 at hShift
    rw [hShift, integral_pow]
    norm_num [sub_neg_eq_add]
    nlinarith [Real.sq_sqrt hu, congrArg (fun t : ℝ => l*t) (Real.sq_sqrt hu)]
  have hAff : (∫ y in -l..l, A+B*(Real.sqrt u-y)^2) =
      (2*l)*(A+B*(u+l^2/3)) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun y : ℝ => B*(Real.sqrt u-y)^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hQ]
    simp only [smul_eq_mul]
    ring
  have hFub := weightedTruncatedMean_fubini hl hR0 hw u
  change weightedTruncatedMean l R w u = (∫ y in -l..l, J y)/(2*l) at hFub
  change (∫ y in -l..l, f (Real.sqrt u-y))/(2*l) =
    A+B*(u+l^2/3)+weightedTruncatedMean l R w u
  rw [hInt, intervalIntegral.integral_add hPInt hJInt, hAff, hFub]
  field_simp [hl.ne']

theorem even_interval_convex_of_third_nonneg {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (he : Function.Even f)
    (hz : iteratedDeriv 1 f 0 = 0)
    (hsign : ∀ x : ℝ, 0≤x → 0 ≤ iteratedDeriv 3 f x)
    {l : ℝ} (hl : 0<l) :
    ConvexOn ℝ (Ici 0) (centeredIntervalMean l f) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0≤x at hx
  change 0≤y at hy
  change centeredIntervalMean l f (a*x+b*y) ≤
    a*centeredIntervalMean l f x+b*centeredIntervalMean l f y
  let U := max x y
  let R := Real.sqrt U+l
  let w : ℝ → ℝ := fun c => iteratedDeriv 3 f c/2
  have hR : 0≤R := by dsimp [R]; linarith [Real.sqrt_nonneg U]
  have hwx : Continuous w := (hf.continuous_iteratedDeriv' 3).div_const _
  have hW := weightedTruncatedMean_convex hl hR hwx
    (fun c hc => div_nonneg (hsign c hc.1) (by norm_num))
  have hxy : 0≤a*x+b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hxyU : a*x+b*y≤U := by
    have H := add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
      (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
    dsimp [U]
    linarith [congrArg (fun z : ℝ => z*max x y) hab]
  have hRepX := centeredIntervalMean_taylor hf he hz hl hx
    (show Real.sqrt x+l≤R from add_le_add_left (Real.sqrt_le_sqrt (le_max_left x y)) _)
  have hRepY := centeredIntervalMean_taylor hf he hz hl hy
    (show Real.sqrt y+l≤R from add_le_add_left (Real.sqrt_le_sqrt (le_max_right x y)) _)
  have hRepXY := centeredIntervalMean_taylor hf he hz hl hxy
    (show Real.sqrt (a*x+b*y)+l≤R from add_le_add_left (Real.sqrt_le_sqrt hxyU) _)
  have hm : weightedTruncatedMean l R w (a*x+b*y) ≤
      a*weightedTruncatedMean l R w x+b*weightedTruncatedMean l R w y :=
    hW.2 hx hy ha hb hab
  rw [hRepXY,hRepX,hRepY]
  change f 0+iteratedDeriv 2 f 0/2*(a*x+b*y+l^2/3)+weightedTruncatedMean l R w (a*x+b*y) ≤
    a*(f 0+iteratedDeriv 2 f 0/2*(x+l^2/3)+weightedTruncatedMean l R w x)+
      b*(f 0+iteratedDeriv 2 f 0/2*(y+l^2/3)+weightedTruncatedMean l R w y)
  nlinarith [congrArg (fun z : ℝ => z*f 0) hab,
    congrArg (fun z : ℝ => z*(iteratedDeriv 2 f 0/2*l^2/3)) hab]

theorem even_first_derivative_zero {f : ℝ → ℝ} (he : Function.Even f) :
    iteratedDeriv 1 f 0 = 0 := by
  have hEq : (fun x : ℝ => f (-x)) = f := funext he
  have h := iteratedDeriv_comp_neg 1 f 0
  rw [hEq] at h
  norm_num [smul_eq_mul] at h
  rw [iteratedDeriv_one]
  linarith

theorem even_interval_concave_of_third_nonpos {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (he : Function.Even f)
    (hsign : ∀ x : ℝ, 0≤x → iteratedDeriv 3 f x≤0)
    {l : ℝ} (hl : 0<l) :
    ConcaveOn ℝ (Ici 0) (centeredIntervalMean l f) := by
  have heNeg : Function.Even (fun x => -f x) := fun x => congrArg Neg.neg (he x)
  have hsNeg : ∀ x : ℝ, 0≤x → 0 ≤ iteratedDeriv 3 (fun x => -f x) x := by
    intro x hx
    rw [iteratedDeriv_fun_neg]
    exact neg_nonneg.mpr (hsign x hx)
  have hc := even_interval_convex_of_third_nonneg hf.neg heNeg
    (even_first_derivative_zero heNeg) hsNeg hl
  have hn := hc.neg
  have hEq : -(centeredIntervalMean l (fun x => -f x)) = centeredIntervalMean l f := by
    funext u
    change -((∫ y in -l..l, -f (Real.sqrt u-y))/(2*l)) =
      (∫ y in -l..l, f (Real.sqrt u-y))/(2*l)
    rw [intervalIntegral.integral_neg]
    ring
  rw [hEq] at hn
  exact hn

#print axioms even_first_derivative_zero
#print axioms even_interval_concave_of_third_nonpos
#print axioms centeredIntervalMean_taylor
#print axioms even_interval_convex_of_third_nonneg
end
end PowerDistance
