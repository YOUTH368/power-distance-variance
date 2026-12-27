/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace
namespace PowerDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared Euclidean norm plus a sufficiently small smooth perturbation
is convex on an actual ball. The constant bounds the operator norm of the
second Fréchet derivative, not an assumed convexity of the perturbation. -/
theorem convexOn_small_smooth_normSq_perturbation
    (f : E→ℝ) (hf : ContDiff ℝ 2 f) {R C t : ℝ}
    (_hC : 0≤C) (ht : 0≤t) (htC : t*C≤2)
    (hb : ∀ z∈closedBall (0:E) R, ‖fderiv ℝ (fderiv ℝ f) z‖≤C) :
    ConvexOn ℝ (closedBall (0:E) R) (fun z=>‖z‖^2+t*f z) := by
  have hball : Convex ℝ (closedBall (0:E) R) := convex_closedBall _ _
  refine ⟨hball,?_⟩
  intro x hx y hy a b ha hb' hab
  let v := y-x
  let L (s:ℝ) := x+s•v
  let P (s:ℝ) := ‖x‖^2+2*s*⟪x,v⟫_ℝ+s^2*‖v‖^2
  let Φ (s:ℝ) := P s+t*f (L s)
  let D (s:ℝ) := 2*⟪x,v⟫_ℝ+2*s*‖v‖^2+t*fderiv ℝ f (L s) v
  let DD (s:ℝ) := 2*‖v‖^2+t*(fderiv ℝ (fderiv ℝ f) (L s) v) v
  have hL (s:ℝ) : HasDerivAt L v s := by
    simpa only [L,one_smul,id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have hP (s:ℝ) : HasDerivAt P (2*⟪x,v⟫_ℝ+2*s*‖v‖^2) s := by
    have h1 : HasDerivAt (fun z:ℝ=>2*z*⟪x,v⟫_ℝ) (2*⟪x,v⟫_ℝ) s := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul (2:ℝ)).mul_const ⟪x,v⟫_ℝ)
    have h2 : HasDerivAt (fun z:ℝ=>z^2*‖v‖^2) (2*s*‖v‖^2) s := by
      simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] using
        (((hasDerivAt_id s).pow 2).mul_const (‖v‖^2))
    exact (h1.const_add (‖x‖^2)).add h2
  have hFD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hFDD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have hΦ (s:ℝ) : HasDerivAt Φ (D s) s := by
    have h := (hFD (L s)).hasFDerivAt.comp_hasDerivAt s (hL s)
    exact (hP s).add (h.const_mul t)
  have hD (s:ℝ) : HasDerivAt D (DD s) s := by
    have h := (hFDD (L s)).hasFDerivAt.comp_hasDerivAt s (hL s)
    have he : HasDerivAt (fun z=>fderiv ℝ f (L z) v) ((fderiv ℝ (fderiv ℝ f) (L s) v) v) s := by
      simpa only [Function.comp_apply,map_zero,add_zero] using h.clm_apply (hasDerivAt_const s v)
    have hlin : HasDerivAt (fun z:ℝ=>2*⟪x,v⟫_ℝ+2*z*‖v‖^2) (2*‖v‖^2) s := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul (2:ℝ)).mul_const (‖v‖^2)).const_add (2*⟪x,v⟫_ℝ)
    exact hlin.add (he.const_mul t)
  have hEq : deriv Φ=D := funext fun s=>(hΦ s).deriv
  have hPoly (s:ℝ) : P s=‖L s‖^2 := by
    unfold P L
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hLmem (s:ℝ) (hs:s∈Icc 0 1) : L s∈closedBall (0:E) R := by
    have hm := hball hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    convert hm using 1
    dsimp [L,v]
    module
  have hConv : ConvexOn ℝ (Icc 0 1) Φ := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) (fun s hs=>(hΦ s).continuousAt.continuousWithinAt)
      (fun s hs=>(hΦ s).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [hEq]
      exact fun s hs=>(hD s).differentiableAt.differentiableWithinAt
    · intro s hs
      change 0≤deriv (deriv Φ) s
      rw [hEq,(hD s).deriv]
      have hz := hLmem s (interior_subset hs)
      have hN := (fderiv ℝ (fderiv ℝ f) (L s)).le_opNorm v
      have hN2 := ((fderiv ℝ (fderiv ℝ f) (L s)) v).le_opNorm v
      have hBound : ‖(fderiv ℝ (fderiv ℝ f) (L s) v) v‖≤C*‖v‖^2 := by
        calc
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) (L s) v‖*‖v‖ := hN2
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) (L s)‖*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)
          _ ≤ (C*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb _ hz) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      have hneg : -(C*‖v‖^2)≤(fderiv ℝ (fderiv ℝ f) (L s) v) v := by
        rw [Real.norm_eq_abs,abs_le] at hBound
        exact hBound.1
      have hmul := mul_le_mul_of_nonneg_left hneg ht
      have hcoef := mul_le_mul_of_nonneg_right htC (sq_nonneg ‖v‖)
      unfold DD
      nlinarith only [hmul,hcoef]
  have hφeq (s:ℝ) : Φ s=‖L s‖^2+t*f (L s) := by unfold Φ; rw [hPoly]
  have hJ := hConv.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) ha hb' hab
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at hJ
  rw [hφeq,hφeq,hφeq] at hJ
  have hL0 : L 0=x := by simp [L]
  have hL1 : L 1=y := by simp [L,v]
  have hLb : L b=a•x+b•y := by
    dsimp [L,v]
    have ha' : a=1-b := by linarith
    rw [ha']
    module
  simpa only [hL0,hL1,hLb,smul_eq_mul] using hJ

/-- Compactness gives an explicit admissible smallness threshold once a
bound on the actual continuous second derivative is selected. -/
theorem small_smooth_normSq_perturbation_convex
    [FiniteDimensional ℝ E] (f:E→ℝ) (hf:ContDiff ℝ 2 f) (R:ℝ) :
    ∃ ε>0, ∀ t:ℝ, 0≤t → t≤ε →
      ConvexOn ℝ (closedBall (0:E) R) (fun x=>‖x‖^2+t*f x) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) := hfd.continuous_fderiv (by norm_num)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn (f:=fderiv ℝ (fderiv ℝ f)) hc.continuousOn
  let C := max D 0
  have hC : 0≤C := le_max_right _ _
  let ε := 2/(C+1)
  have hε : 0<ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro t ht hte
  apply convexOn_small_smooth_normSq_perturbation f hf hC ht
  · have h := (le_div_iff₀ (show 0<C+1 by linarith)).1 hte
    nlinarith only [h,ht]
  · exact fun z hz=>(hD z hz).trans (le_max_left _ _)

#print axioms convexOn_small_smooth_normSq_perturbation
#print axioms small_smooth_normSq_perturbation_convex
end PowerDistance
