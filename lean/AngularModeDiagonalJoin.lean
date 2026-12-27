/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace PowerDistance
noncomputable section
open Filter Set
open scoped Topology

/-- Scalar limit of the angular anti-mode realization coefficient.
Only the normalized first and second moments and the vanishing angular
energy contribute; the denominator stays nonzero in the limit. -/
theorem angular_mode_coefficient_tendsto {ι : Type*} {l : Filter ι}
    (m₁ m₂ E : ι→ℝ) {d k : ℝ} (hd : 0 < d)
    (hm₁ : Tendsto m₁ l (𝓝 1)) (hm₂ : Tendsto m₂ l (𝓝 1))
    (hE : Tendsto E l (𝓝 0)) :
    Tendsto (fun n => (k*d/4*m₂ n+d^2/4*E n)/(d/4*m₁ n)^2) l (𝓝 (4*k/d)) := by
  have hN : Tendsto (fun n => k*d/4*m₂ n+d^2/4*E n) l (𝓝 (k*d/4)) := by
    simpa only [mul_one,mul_zero,add_zero] using
      (tendsto_const_nhds.mul hm₂).add (tendsto_const_nhds.mul hE)
  have hD : Tendsto (fun n => (d/4*m₁ n)^2) l (𝓝 ((d/4)^2)) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x:=d/4)).mul hm₁).pow 2
  have h := hN.div hD (by positivity : (d/4)^2≠0)
  have hval : (k*d/4)/((d/4)^2)=4*k/d := by field_simp [hd.ne']
  rw [hval] at h
  exact h

/-- Two-stage diagonal realization: choose a high-frequency mode first,
then a sufficiently small physical perturbation in that fixed mode.
Admissibility and positivity of the mismatch are retained. -/
theorem two_stage_mode_realization {B : ℕ→ℝ} {T M : ℕ→ℝ→ℝ}
    {P : ℕ→ℝ→ℝ→Prop} {c : ℝ}
    (hB : Tendsto B atTop (𝓝 c))
    (hT : ∀ n : ℕ, Tendsto (T n) (𝓝[>] (0:ℝ)) (𝓝 (B n)))
    (hP : ∀ n : ℕ, ∀ h>0, ∀ᶠ t in 𝓝[>] (0:ℝ), P n t h)
    (hM : ∀ n : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), 0<M n t)
    {ε h : ℝ} (hε : 0<ε) (hh : 0<h) :
    ∃ n : ℕ, ∃ t : ℝ, 0<t ∧ P n t h ∧ 0<M n t ∧ T n t<c+ε := by
  have hBn : ∀ᶠ n in atTop, B n<c+ε := hB.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n,hn⟩ := hBn.exists
  have hTn : ∀ᶠ t in 𝓝[>] (0:ℝ), T n t<c+ε := (hT n).eventually (Iio_mem_nhds hn)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t ∧ P n t h ∧ 0<M n t ∧ T n t<c+ε := by
    filter_upwards [ht,hP n h hh,hM n,hTn] with t ht htP htM htT
    exact ⟨ht,htP,htM,htT⟩
  obtain ⟨t,ht'⟩ := hall.exists
  exact ⟨n,t,ht'⟩

/-- Actual target coefficient for the anti-mode diagonal, with no uniform
physical small-perturbation convergence in the mode index required. -/
theorem angular_mode_diagonal_realization
    (m₁ m₂ E : ℕ→ℝ) {d k : ℝ} (hd : 0 < d)
    (hm₁ : Tendsto m₁ atTop (𝓝 1)) (hm₂ : Tendsto m₂ atTop (𝓝 1))
    (hE : Tendsto E atTop (𝓝 0)) {T M : ℕ→ℝ→ℝ} {P : ℕ→ℝ→ℝ→Prop}
    (hT : ∀ n : ℕ, Tendsto (T n) (𝓝[>] (0:ℝ))
      (𝓝 ((k*d/4*m₂ n+d^2/4*E n)/(d/4*m₁ n)^2)))
    (hP : ∀ n : ℕ, ∀ h>0, ∀ᶠ t in 𝓝[>] (0:ℝ), P n t h)
    (hM : ∀ n : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), 0<M n t)
    {ε h : ℝ} (hε : 0<ε) (hh : 0<h) :
    ∃ n : ℕ, ∃ t : ℝ, 0<t ∧ P n t h ∧ 0<M n t ∧ T n t<4*k/d+ε :=
  two_stage_mode_realization (angular_mode_coefficient_tendsto m₁ m₂ E hd hm₁ hm₂ hE) hT hP hM hε hh

#print axioms angular_mode_coefficient_tendsto
#print axioms two_stage_mode_realization
#print axioms angular_mode_diagonal_realization
end
end PowerDistance
