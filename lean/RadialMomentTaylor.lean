/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
open Set Filter
open scoped Topology
namespace PowerDistance
noncomputable section

/-- The exact local quadratic Taylor coefficient of a real power at one.
The estimate is uniform on a sufficiently small neighborhood and includes
the point x = 1, without imposing q≥2. -/
theorem radial_rpow_taylor_two (q : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ x : ℝ, |x-1|<δ →
      |x^q-1-q*(x-1)-(q*(q-1)/2)*(x-1)^2|≤ε*(x-1)^2 := by
  let f : ℝ → ℝ := fun x => x^q
  let s : Set ℝ := Ioi 0
  have h1s : (1:ℝ)∈s := by change (0:ℝ)<1; norm_num
  have hF : ContDiffOn ℝ 2 f s := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (n:=2) (p:=q)
      (ne_of_gt (show 0<x from hx))).contDiffWithinAt
  have hd : UniqueDiffOn ℝ s := uniqueDiffOn_Ioi 0
  have h1 : iteratedDerivWithin 1 f s 1 = q := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hd
      ((Real.contDiffAt_rpow_const_of_ne (n:=1) (p:=q) one_ne_zero)) h1s,
      iteratedDeriv_one]
    change deriv (fun x:ℝ => x^q) 1=q
    rw [Real.deriv_rpow_const,Real.one_rpow,mul_one]
  have h2 : iteratedDerivWithin 2 f s 1=q*(q-1) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hd
      ((Real.contDiffAt_rpow_const_of_ne (n:=2) (p:=q) one_ne_zero)) h1s]
    change iteratedDeriv (1+1) (fun x:ℝ => x^q) 1=q*(q-1)
    rw [iteratedDeriv_succ,iteratedDeriv_one,Real.deriv_rpow_const',
      deriv_const_mul_field,Real.deriv_rpow_const,Real.one_rpow,mul_one]
  have hpoly (x : ℝ) : taylorWithinEval f 2 s 1 x =
      1+q*(x-1)+(q*(q-1)/2)*(x-1)^2 := by
    rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,taylor_within_zero_eval]
    norm_num [h1,h2,f,smul_eq_mul]
    ring
  have hO := taylor_isLittleO (n:=2) (x₀:=1) (show Convex ℝ s from convex_Ioi 0) h1s hF
  have hs : s ∈ 𝓝 (1:ℝ) := isOpen_Ioi.mem_nhds h1s
  rw [nhdsWithin_eq_nhds.2 hs] at hO
  have hB := hO.bound hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hh := hsub (show x∈Metric.ball 1 δ from by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  change ‖f x-taylorWithinEval f 2 s 1 x‖≤ε*‖(x-1)^2‖ at hh
  rw [hpoly,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (x-1))] at hh
  have he : x^q-1-q*(x-1)-(q*(q-1)/2)*(x-1)^2 =
      x^q-(1+q*(x-1)+(q*(q-1)/2)*(x-1)^2) := by ring
  rw [he]
  exact hh

#print axioms radial_rpow_taylor_two
end
end PowerDistance
