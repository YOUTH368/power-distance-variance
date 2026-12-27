/- SPDX-License-Identifier: MIT -/
import SmoothConvexPerturbation
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace
namespace PowerDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual bounded sublevel perturbation. A cutoff ball of radius two makes
arbitrary globally smooth angular extensions admissible; for small t the
outer cutoff is inactive near the true boundary. -/
def smoothPerturbationBody (f:E→ℝ) (t:ℝ) : Set E :=
  {x∈closedBall (0:E) 2 | ‖x‖^2+t*f x≤1}

/-- For every globally C² even perturbation, a genuinely compact, convex,
centrally symmetric body exists at every sufficiently small nonnegative
parameter. The inner and outer spherical sandwich is quantitatively
controlled by the actual bound on f, not postulated. -/
theorem smoothPerturbationBody_actual (f:E→ℝ) (hf:ContDiff ℝ 2 f)
    (heven:∀ x:E,f (-x)=f x) :
    ∃ ε>0, ∃ M≥0, ∀ t:ℝ, 0≤t → t≤ε →
      IsCompact (smoothPerturbationBody f t) ∧ Convex ℝ (smoothPerturbationBody f t) ∧
      (∀ x∈smoothPerturbationBody f t,-x∈smoothPerturbationBody f t) ∧
      0<1-t*M ∧
      closedBall (0:E) (√(1-t*M))⊆smoothPerturbationBody f t ∧
      smoothPerturbationBody f t⊆closedBall (0:E) (√(1+t*M)) := by
  obtain ⟨ε₀,hε₀,hconv⟩ := small_smooth_normSq_perturbation_convex f hf 2
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn hf.continuous.continuousOn
  let M := max D 0
  have hM : 0≤M := le_max_right _ _
  let ε := min ε₀ (1/(2*(M+1)))
  have hε : 0<ε := lt_min hε₀ (by positivity)
  refine ⟨ε,hε,M,hM,?_⟩
  intro t ht hte
  let K := smoothPerturbationBody f t
  have hCt : ConvexOn ℝ (closedBall (0:E) 2) (fun x=>‖x‖^2+t*f x) := hconv t ht (hte.trans (min_le_left _ _))
  have htc : t*M≤1/2 := by
    have hh := (le_div_iff₀ (show 0<2*(M+1) by positivity)).1 (hte.trans (min_le_right _ _))
    nlinarith only [hh,ht]
  have hKclosed : IsClosed K := by
    unfold K smoothPerturbationBody
    exact isClosed_closedBall.inter (isClosed_le (continuous_norm.pow 2 |>.add (continuous_const.mul hf.continuous)) continuous_const)
  have hKsub : K⊆closedBall (0:E) 2 := fun x hx=>hx.1
  have hKc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hKclosed hKsub
  have hKconv : Convex ℝ K := hCt.convex_le 1
  have hKsym : ∀ x∈K,-x∈K := by
    intro x hx
    change (-x∈closedBall (0:E) 2) ∧ ‖-x‖^2+t*f (-x)≤1
    refine ⟨?_,?_⟩
    · simpa only [mem_closedBall,dist_zero_right,norm_neg] using hx.1
    · simpa only [norm_neg,heven] using hx.2
  have hlow : 0<1-t*M := by linarith
  have hInner : closedBall (0:E) (√(1-t*M))⊆K := by
    intro x hx
    have hn : ‖x‖≤√(1-t*M) := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hs : √(1-t*M)≤2 := by
      have hsq := Real.sq_sqrt hlow.le
      nlinarith [Real.sqrt_nonneg (1-t*M),mul_nonneg ht hM]
    have hx' : x∈closedBall (0:E) 2 := by simpa only [mem_closedBall,dist_zero_right] using hn.trans hs
    have hfM : |f x|≤M := by simpa only [Real.norm_eq_abs] using (hD x hx').trans (le_max_left _ _)
    have h1 : ‖x‖^2≤1-t*M := by
      have hp := pow_le_pow_left₀ (norm_nonneg x) hn 2
      rwa [Real.sq_sqrt hlow.le] at hp
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hfM).2 ht
    exact ⟨hx',by linarith⟩
  have hOuter : K⊆closedBall (0:E) (√(1+t*M)) := by
    intro x hx
    have hfM : |f x|≤M := by simpa only [Real.norm_eq_abs] using (hD x hx.1).trans (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hfM).1 ht
    have h1 : ‖x‖^2≤1+t*M := by linarith only [hx.2,h2]
    have hh := Real.sq_sqrt (show 0≤1+t*M by positivity)
    have h : ‖x‖≤√(1+t*M) := by nlinarith [norm_nonneg x,Real.sqrt_nonneg (1+t*M)]
    simpa only [mem_closedBall,dist_zero_right] using h
  exact ⟨hKc,hKconv,hKsym,hlow,hInner,hOuter⟩

#print axioms smoothPerturbationBody_actual
end PowerDistance
