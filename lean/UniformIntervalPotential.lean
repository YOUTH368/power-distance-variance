/- SPDX-License-Identifier: MIT -/
import IntervalPowerSlope
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Real Set MeasureTheory intervalIntegral

/-- Primitive of the absolute power integrand, defined by its actual
interval integral. -/
def absPowerPrimitive (q x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, |t|^q

theorem absPowerPrimitive_hasDerivAt {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    HasDerivAt (absPowerPrimitive q) (|x|^q) x := by
  have hc : Continuous (fun t : ℝ => |t|^q) :=
    (Real.continuous_rpow_const hq).comp continuous_abs
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem absPowerPrimitive_continuous {q : ℝ} (hq : 0 ≤ q) :
    Continuous (absPowerPrimitive q) := by
  have hd : Differentiable ℝ (absPowerPrimitive q) := fun x =>
    (absPowerPrimitive_hasDerivAt hq x).differentiableAt
  exact hd.continuous

/-- Uniform symmetric interval potential as a function of squared
radius u, written as a moving interval integral. -/
def uniformIntervalPotential (a q u : ℝ) : ℝ :=
  (absPowerPrimitive q (√u+a)-absPowerPrimitive q (√u-a))/(2*a)

/-- Actual expectation of the q-th power distance to a uniform point
in [-a,a]. The factor 2a is the interval volume. -/
def uniformIntervalExpectation (a q u : ℝ) : ℝ :=
  (∫ z in -a..a, |√u-z|^q)/(2*a)

theorem uniformIntervalPotential_eq_expectation (a q u : ℝ) (hq : 0 ≤ q) :
    uniformIntervalPotential a q u = uniformIntervalExpectation a q u := by
  have hc : Continuous (fun t : ℝ => |t|^q) :=
    (Real.continuous_rpow_const hq).comp continuous_abs
  have hdiff :
      absPowerPrimitive q (√u+a)-absPowerPrimitive q (√u-a) =
        ∫ t in (√u-a)..(√u+a), |t|^q := by
    unfold absPowerPrimitive
    exact intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hsub := intervalIntegral.integral_comp_mul_add
    (f:=fun t : ℝ => |t|^q) (a:=-a) (b:=a) (c:=-1) (by norm_num) (√u)
  have hf : (fun z : ℝ => |√u-z|^q) =
      (fun z : ℝ => |(-1)*z+√u|^q) := by
    funext z
    rw [show √u-z=(-1)*z+√u by ring]
  have hShift : (∫ z in -a..a, |√u-z|^q) =
      -(∫ t in (√u+a)..(√u-a), |t|^q) := by
    rw [hf,hsub]
    simp [smul_eq_mul,add_comm,sub_eq_add_neg]
  have hFlip : (∫ t in (√u+a)..(√u-a), |t|^q) =
      -(∫ t in (√u-a)..(√u+a), |t|^q) := intervalIntegral.integral_symm _ _
  unfold uniformIntervalPotential uniformIntervalExpectation
  rw [hdiff,hShift,hFlip,neg_neg]

/-- Differentiability at every strictly positive squared radius,
including the touching point sqrt(u)=a. The derivative is the exact
global raw slope divided by 4a. -/
theorem uniformIntervalPotential_hasDerivAt {a q u : ℝ}
    (ha : 0 < a) (hq : 1 ≤ q) (hu : 0 < u) :
    HasDerivAt (uniformIntervalPotential a q) (uniformSlope a q (√u)/(4*a)) u := by
  have hr : 0 < √u := Real.sqrt_pos.2 hu
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have hp := (absPowerPrimitive_hasDerivAt (by linarith : 0≤q) (√u+a)).comp u (hs.add_const a)
  have hm := (absPowerPrimitive_hasDerivAt (by linarith : 0≤q) (√u-a)).comp u (hs.sub_const a)
  have h := (hp.sub hm).div_const (2*a)
  have hN : |√u+a|=a+√u := by rw [abs_of_pos (by linarith : 0<√u+a)];ring
  have hM : |√u-a|=|a-√u| := abs_sub_comm _ _
  have hE : uniformSlope a q (√u)/(4*a) =
      (|√u+a|^q*(1/(2*√u)) - |√u-a|^q*(1/(2*√u)))/(2*a) := by
    rw [hN,hM,uniformSlope]
    field_simp [ha.ne',hr.ne']
    ring
  rw [hE]
  exact h

theorem uniformIntervalPotential_continuous {a q : ℝ} (hq : 0 ≤ q) :
    Continuous (uniformIntervalPotential a q) := by
  have hc := absPowerPrimitive_continuous hq
  exact ((hc.comp (Real.continuous_sqrt.add continuous_const)).sub
    (hc.comp (Real.continuous_sqrt.sub continuous_const))).div_const _

/-- Core scalar theorem: squared-radius uniform interval power-distance
potential is concave for every real exponent 1≤q≤2, including u=0. -/
theorem uniformIntervalPotential_concave {a q : ℝ} (ha : 0 < a)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (uniformIntervalPotential a q) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (uniformIntervalPotential_continuous (by linarith)).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact (uniformIntervalPotential_hasDerivAt ha hq1 hu).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(uniformIntervalPotential_hasDerivAt ha hq1 hx).deriv,
      (uniformIntervalPotential_hasDerivAt ha hq1 hy).deriv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact uniformSlope_antitone ha hq1 hq2 (Real.sqrt_pos.2 hx)
      (Real.sqrt_pos.2 hy) (Real.sqrt_le_sqrt hxy)

/-- Core scalar convexity theorem, actually stronger than necessary:
every real exponent q≥2, not only the interval 2≤q≤4. -/
theorem uniformIntervalPotential_convex {a q : ℝ} (ha : 0 < a) (hq : 2 ≤ q) :
    ConvexOn ℝ (Ici 0) (uniformIntervalPotential a q) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (uniformIntervalPotential_continuous (by linarith)).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact (uniformIntervalPotential_hasDerivAt ha (by linarith) hu).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(uniformIntervalPotential_hasDerivAt ha (by linarith) hx).deriv,
      (uniformIntervalPotential_hasDerivAt ha (by linarith) hy).deriv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact uniformSlope_monotone ha hq (Real.sqrt_pos.2 hx)
      (Real.sqrt_pos.2 hy) (Real.sqrt_le_sqrt hxy)

/-- Exact theorem for the actual normalized integral defining the
uniform-interval expectation, not just an auxiliary formula. -/
theorem uniformIntervalExpectation_concave {a q : ℝ} (ha : 0 < a)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (uniformIntervalExpectation a q) := by
  have h : uniformIntervalPotential a q = uniformIntervalExpectation a q :=
    funext (fun u => uniformIntervalPotential_eq_expectation a q u (by linarith))
  rw [←h]
  exact uniformIntervalPotential_concave ha hq1 hq2

theorem uniformIntervalExpectation_convex {a q : ℝ} (ha : 0 < a) (hq : 2 ≤ q) :
    ConvexOn ℝ (Ici 0) (uniformIntervalExpectation a q) := by
  have h : uniformIntervalPotential a q = uniformIntervalExpectation a q :=
    funext (fun u => uniformIntervalPotential_eq_expectation a q u (by linarith))
  rw [←h]
  exact uniformIntervalPotential_convex ha hq

#print axioms absPowerPrimitive_hasDerivAt
#print axioms uniformIntervalPotential_eq_expectation
#print axioms uniformIntervalPotential_hasDerivAt
#print axioms uniformIntervalPotential_concave
#print axioms uniformIntervalPotential_convex
#print axioms uniformIntervalExpectation_concave
#print axioms uniformIntervalExpectation_convex
end PowerDistance
