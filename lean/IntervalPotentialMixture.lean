/- SPDX-License-Identifier: MIT -/
import UniformIntervalPotential
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Real Set MeasureTheory

/-- Radius-zero case is a point mass, not the zero-valued convention
of the interval integral divided by zero. -/
def radiusPotential (a q u : ℝ) : ℝ :=
  if a=0 then u^(q/2) else uniformIntervalExpectation a q u

theorem radiusPotential_zero_actual {q u : ℝ} (hu : 0  ≤  u) :
    radiusPotential 0 q u = (√u)^q := by
  rw [radiusPotential,if_pos rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hu]
  congr 1
  ring

theorem radiusPotential_concave {a q : ℝ} (ha : 0  ≤  a)
    (hq1 : 1  ≤  q) (hq2 : q  ≤  2) :
    ConcaveOn ℝ (Ici 0) (radiusPotential a q) := by
  by_cases hz : a=0
  · change ConcaveOn ℝ (Ici 0) (fun u => if a=0 then u^(q/2) else uniformIntervalExpectation a q u)
    simp only [if_pos hz]
    exact Real.concaveOn_rpow (by linarith : 0 ≤ q/2) (by linarith : q/2 ≤ 1)
  · change ConcaveOn ℝ (Ici 0) (fun u => if a=0 then u^(q/2) else uniformIntervalExpectation a q u)
    simp only [if_neg hz]
    exact uniformIntervalExpectation_concave (lt_of_le_of_ne ha (Ne.symm hz)) hq1 hq2

theorem radiusPotential_convex {a q : ℝ} (ha : 0  ≤  a) (hq : 2  ≤  q) :
    ConvexOn ℝ (Ici 0) (radiusPotential a q) := by
  by_cases hz : a=0
  · change ConvexOn ℝ (Ici 0) (fun u => if a=0 then u^(q/2) else uniformIntervalExpectation a q u)
    simp only [if_pos hz]
    exact convexOn_rpow (by linarith : 1 ≤ q/2)
  · change ConvexOn ℝ (Ici 0) (fun u => if a=0 then u^(q/2) else uniformIntervalExpectation a q u)
    simp only [if_neg hz]
    exact uniformIntervalExpectation_convex (lt_of_le_of_ne ha (Ne.symm hz)) hq

/-- Nonnegative scaling of squared radius preserves concavity, and
nonnegative weights preserve the inequality. This covers projected
radius c=|θ·e|², including c=0. -/
theorem scaled_radiusPotential_concave {a q c w : ℝ}
    (ha : 0  ≤  a) (hc : 0  ≤  c) (hw : 0  ≤  w)
    (hq1 : 1  ≤  q) (hq2 : q  ≤  2) :
    ConcaveOn ℝ (Ici 0) (fun u => w*radiusPotential a q (c*u)) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p t hp ht hpt
  have hx' : c*x ∈ Ici (0:ℝ) := mul_nonneg hc hx
  have hy' : c*y ∈ Ici (0:ℝ) := mul_nonneg hc hy
  have h := (radiusPotential_concave ha hq1 hq2).2 hx' hy' hp ht hpt
  simp only [smul_eq_mul] at h ⊢
  rw [show c*(p*x+t*y)=p*(c*x)+t*(c*y) by ring]
  calc
    p*(w*radiusPotential a q (c*x))+t*(w*radiusPotential a q (c*y)) =
      w*(p*radiusPotential a q (c*x)+t*radiusPotential a q (c*y)) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left h hw

theorem scaled_radiusPotential_convex {a q c w : ℝ}
    (ha : 0  ≤  a) (hc : 0  ≤  c) (hw : 0  ≤  w) (hq : 2  ≤  q) :
    ConvexOn ℝ (Ici 0) (fun u => w*radiusPotential a q (c*u)) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy p t hp ht hpt
  have hx' : c*x ∈ Ici (0:ℝ) := mul_nonneg hc hx
  have hy' : c*y ∈ Ici (0:ℝ) := mul_nonneg hc hy
  have h := (radiusPotential_convex ha hq).2 hx' hy' hp ht hpt
  simp only [smul_eq_mul] at h ⊢
  rw [show c*(p*x+t*y)=p*(c*x)+t*(c*y) by ring]
  calc
    _  ≤  w*(p*radiusPotential a q (c*x)+t*radiusPotential a q (c*y)) :=
      mul_le_mul_of_nonneg_left h hw
    _ = _ := by ring

variable {ι : Type*} [MeasurableSpace ι]

/-- Arbitrary positively weighted mixtures of scaled uniform interval
potentials. Integrability is explicit; a geometric layer-cake or
projection representation is an independent application. -/
def mixedRadiusPotential (μ : Measure ι) (rad scale weight : ι → ℝ)
    (q u : ℝ) : ℝ :=
  ∫ z, weight z * radiusPotential (rad z) q (scale z*u) ∂μ

theorem mixedRadiusPotential_concave (μ : Measure ι) (rad scale weight : ι → ℝ)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hNonneg : ∀ᵐ z ∂μ, 0 ≤ rad z ∧ 0 ≤ scale z ∧ 0 ≤ weight z)
    (hInt : ∀ u ≥ 0, Integrable (fun z => weight z * radiusPotential (rad z) q (scale z*u)) μ) :
    ConcaveOn ℝ (Ici 0) (mixedRadiusPotential μ rad scale weight q) := by
  apply integral_concaveOn_of_integrand_ae (convex_Ici 0) _ (fun u hu => hInt u hu)
  filter_upwards [hNonneg] with z hz
  exact scaled_radiusPotential_concave hz.1 hz.2.1 hz.2.2 hq1 hq2

theorem mixedRadiusPotential_convex (μ : Measure ι) (rad scale weight : ι → ℝ)
    {q : ℝ} (hq : 2 ≤ q)
    (hNonneg : ∀ᵐ z ∂μ, 0 ≤ rad z ∧ 0 ≤ scale z ∧ 0 ≤ weight z)
    (hInt : ∀ u ≥ 0, Integrable (fun z => weight z * radiusPotential (rad z) q (scale z*u)) μ) :
    ConvexOn ℝ (Ici 0) (mixedRadiusPotential μ rad scale weight q) := by
  apply integral_convexOn_of_integrand_ae (convex_Ici 0) _ (fun u hu => hInt u hu)
  filter_upwards [hNonneg] with z hz
  exact scaled_radiusPotential_convex hz.1 hz.2.1 hz.2.2 hq

/-- Exact Jensen transfer for any integrable nonnegative squared-radius
variable under a probability law, conditional on mixture continuity and
integrability. These hypotheses are explicit geometric proof obligations. -/
theorem mixedRadiusPotential_Jensen_concave
    {κ : Type*} [MeasurableSpace κ] (ν : Measure κ) [IsProbabilityMeasure ν]
    (μ : Measure ι) (rad scale weight : ι → ℝ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hNonneg : ∀ᵐ z ∂μ, 0 ≤ rad z ∧ 0 ≤ scale z ∧ 0 ≤ weight z)
    (hInt : ∀ u ≥ 0, Integrable (fun z => weight z * radiusPotential (rad z) q (scale z*u)) μ)
    (hCont : ContinuousOn (mixedRadiusPotential μ rad scale weight q) (Ici 0))
    (X : κ → ℝ) (hX : ∀ᵐ x ∂ν, 0 ≤ X x) (hXi : Integrable X ν)
    (hExp : Integrable (fun x => mixedRadiusPotential μ rad scale weight q (X x)) ν) :
    (∫ x, mixedRadiusPotential μ rad scale weight q (X x) ∂ν)  ≤ 
      mixedRadiusPotential μ rad scale weight q (∫ x, X x ∂ν) :=
  (mixedRadiusPotential_concave μ rad scale weight hq1 hq2 hNonneg hInt).le_map_integral
    hCont isClosed_Ici hX hXi hExp

theorem mixedRadiusPotential_Jensen_convex
    {κ : Type*} [MeasurableSpace κ] (ν : Measure κ) [IsProbabilityMeasure ν]
    (μ : Measure ι) (rad scale weight : ι → ℝ) {q : ℝ} (hq : 2 ≤ q)
    (hNonneg : ∀ᵐ z ∂μ, 0 ≤ rad z ∧ 0 ≤ scale z ∧ 0 ≤ weight z)
    (hInt : ∀ u ≥ 0, Integrable (fun z => weight z * radiusPotential (rad z) q (scale z*u)) μ)
    (hCont : ContinuousOn (mixedRadiusPotential μ rad scale weight q) (Ici 0))
    (X : κ → ℝ) (hX : ∀ᵐ x ∂ν, 0 ≤ X x) (hXi : Integrable X ν)
    (hExp : Integrable (fun x => mixedRadiusPotential μ rad scale weight q (X x)) ν) :
    mixedRadiusPotential μ rad scale weight q (∫ x, X x ∂ν)  ≤ 
      (∫ x, mixedRadiusPotential μ rad scale weight q (X x) ∂ν) :=
  (mixedRadiusPotential_convex μ rad scale weight hq hNonneg hInt).map_integral_le
    hCont isClosed_Ici hX hXi hExp

#print axioms radiusPotential_zero_actual
#print axioms radiusPotential_concave
#print axioms radiusPotential_convex
#print axioms scaled_radiusPotential_concave
#print axioms scaled_radiusPotential_convex
#print axioms mixedRadiusPotential_concave
#print axioms mixedRadiusPotential_convex
#print axioms mixedRadiusPotential_Jensen_concave
#print axioms mixedRadiusPotential_Jensen_convex
end PowerDistance
