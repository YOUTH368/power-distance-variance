/- SPDX-License-Identifier: MIT -/
import PowerDistanceComparison
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Power-distance moments of probability pairs are integrable when the
pair distances have an essential finite upper bound and exponent is nonnegative. -/
theorem pairPower_integrable_of_bounded (μ : Measure E) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ᵐ z : E×E ∂(μ.prod μ), dist z.1 z.2 ≤ C) :
    Integrable (fun z : E×E => dist z.1 z.2 ^ q) (μ.prod μ) := by
  have hc : Continuous (fun z : E×E => dist z.1 z.2 ^ q) :=
    continuous_dist.rpow_const (fun _ => Or.inr hq)
  apply Integrable.of_bound hc.measurable.aestronglyMeasurable (C^q)
  filter_upwards [hbound] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact Real.rpow_le_rpow dist_nonneg hz hq

/-- A measurable metric similarity scales every nonnegative pair
distance moment by its exact power (including nonintegrable zero-integral
convention in Mathlib). -/
theorem pairPowerMoment_map_similarity (μ : Measure E) [IsProbabilityMeasure μ]
    (T : E → E) (hT : Measurable T) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hdist : ∀ x y, dist (T x) (T y)=s*dist x y) :
    pairPowerMoment (Measure.map T μ) q = s^q*pairPowerMoment μ q := by
  have hc : Continuous (fun z : E×E => dist z.1 z.2 ^ q) :=
    continuous_dist.rpow_const (fun _ => Or.inr hq)
  unfold pairPowerMoment
  rw [Measure.map_prod_map μ μ hT hT,integral_map (hT.prodMap hT).aemeasurable
    hc.measurable.aestronglyMeasurable]
  have he : (fun z : E×E => dist (Prod.map T T z).1 (Prod.map T T z).2 ^ q) =
      fun z : E×E => s^q*(dist z.1 z.2 ^ q) := by
    funext z
    change dist (T z.1) (T z.2)^q = _
    rw [hdist,Real.mul_rpow hs dist_nonneg]
  rw [he,integral_const_mul]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Normalized comparison for actual independent pair-distance variances.
Only moment scaling, integrability and the explicitly displayed analytic
cross-energy hypotheses are used. -/
theorem pairPowerVariance_normalized_actual (μ ν β : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure β] (p m : ℝ) (hm : 0 ≤ m)
    (ha1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (μ.prod μ))
    (ha2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (μ.prod μ))
    (hb1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (β.prod β))
    (hb2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (β.prod β))
    (hscale1 : pairPowerMoment ν p = m^(p/2)*pairPowerMoment β p)
    (hscale2 : pairPowerMoment ν (2*p) = m^p*pairPowerMoment β (2*p))
    (hCp : pairPowerCross μ ν p ≤ pairPowerMoment ν p)
    (hEp : crossEnergy (pairPowerMoment μ p) (pairPowerMoment ν p) (pairPowerCross μ ν p) ≤ 0)
    (hC2p : pairPowerMoment ν (2*p) ≤ pairPowerCross μ ν (2*p))
    (hE2p : 0 ≤ crossEnergy (pairPowerMoment μ (2*p)) (pairPowerMoment ν (2*p))
      (pairPowerCross μ ν (2*p))) :
    m^p * pairPowerVariance β p ≤ pairPowerVariance μ p := by
  rw [pairPowerVariance_eq μ p ha1 ha2,pairPowerVariance_eq β p hb1 hb2]
  exact power_variance_normalized_cross hm (pairPowerMoment_nonneg μ p)
    hscale1 hscale2 hCp hEp hC2p hE2p

/-- Scale a comparison probability law by any measurable similarity with
factor sqrt(m); no explicit moment-scaling premises are needed in this
actual normalized variance comparison. -/
theorem pairPowerVariance_normalized_similarity (μ β : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure β] (p m : ℝ)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (T : E → E) (hT : Measurable T)
    (hdist : ∀ x y, dist (T x) (T y)=Real.sqrt m*dist x y)
    (ha1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (μ.prod μ))
    (ha2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (μ.prod μ))
    (hb1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (β.prod β))
    (hb2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (β.prod β))
    (hCp : pairPowerCross μ (Measure.map T β) p ≤ pairPowerMoment (Measure.map T β) p)
    (hEp : crossEnergy (pairPowerMoment μ p) (pairPowerMoment (Measure.map T β) p)
      (pairPowerCross μ (Measure.map T β) p) ≤ 0)
    (hC2p : pairPowerMoment (Measure.map T β) (2*p) ≤ pairPowerCross μ (Measure.map T β) (2*p))
    (hE2p : 0 ≤ crossEnergy (pairPowerMoment μ (2*p)) (pairPowerMoment (Measure.map T β) (2*p))
      (pairPowerCross μ (Measure.map T β) (2*p))) :
    m^p * pairPowerVariance β p ≤ pairPowerVariance μ p := by
  have hs : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hscale1 := pairPowerMoment_map_similarity β T hT hs hp hdist
  have hscale2 := pairPowerMoment_map_similarity β T hT hs (show 0 ≤ 2*p by positivity) hdist
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hm,show (1/2:ℝ)*p=p/2 by ring] at hscale1
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hm,show (1/2:ℝ)*(2*p)=p by ring] at hscale2
  exact pairPowerVariance_normalized_actual μ (Measure.map T β) β p m hm
    ha1 ha2 hb1 hb2 hscale1 hscale2 hCp hEp hC2p hE2p

/-- Nonconstant scalar laws with separated positive-measure events have
strictly positive variance. The hypotheses are directly checkable for
uniform ball distances; no assumption of absolute continuity is hidden. -/
theorem scalarVariance_pos_of_events {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (h1 : Integrable f μ) (h2 : Integrable (fun x => f x^2) μ)
    {a b : ℝ} (hab : a < b) (hlow : 0 < μ {x | f x ≤ a})
    (hhigh : 0 < μ {x | b ≤ f x}) :
    0 < momentVariance (∫ x, f x ∂μ) (∫ x, f x^2 ∂μ) := by
  let m := ∫ x, f x ∂μ
  have he := integral_centered_square_eq μ f h1 h2
  change (∫ x, (f x-m)^2 ∂μ) = momentVariance m (∫ x, f x^2 ∂μ) at he
  rw [← he]
  have hmul : Integrable (fun x => (2*m)*f x) μ := h1.const_mul _
  have hconst : Integrable (fun _ : α => m^2) μ := integrable_const _
  have hfi : Integrable (fun x => (f x-m)^2) μ := by
    have hf : (fun x => (f x-m)^2) = fun x => f x^2-(2*m)*f x+m^2 := by
      funext x
      ring
    rw [hf]
    exact (h2.sub hmul).add hconst
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x-m)) hfi).2
  by_cases hm : m < b
  · have hs : {x | b ≤ f x} ⊆ Function.support (fun x => (f x-m)^2) := by
      intro x hx
      change b ≤ f x at hx
      exact (ne_of_gt (sq_pos_of_ne_zero (by linarith : f x-m ≠ 0)))
    exact hhigh.trans_le (measure_mono hs)
  · have hs : {x | f x ≤ a} ⊆ Function.support (fun x => (f x-m)^2) := by
      intro x hx
      change f x ≤ a at hx
      exact (ne_of_gt (sq_pos_of_ne_zero (by linarith : f x-m ≠ 0)))
    exact hlow.trans_le (measure_mono hs)

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Strict positivity of the actual pair power-distance variance follows
from two separated positive-probability distance-power events. -/
theorem pairPowerVariance_pos_of_events (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ)
    (h1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (μ.prod μ))
    (h2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (μ.prod μ))
    {a b : ℝ} (hab : a < b)
    (hlow : 0 < (μ.prod μ) {z : E×E | dist z.1 z.2 ^ p ≤ a})
    (hhigh : 0 < (μ.prod μ) {z : E×E | b ≤ dist z.1 z.2 ^ p}) :
    0 < pairPowerVariance μ p := by
  rw [pairPowerVariance_eq μ p h1 h2]
  have he : (fun z : E×E => (dist z.1 z.2 ^ p)^2) =
      fun z : E×E => dist z.1 z.2 ^ (2*p) := by
    funext z
    rw [← Real.rpow_mul_natCast dist_nonneg]
    congr 1
    push_cast
    ring
  have h := scalarVariance_pos_of_events (μ.prod μ) (fun z : E×E => dist z.1 z.2 ^ p)
    h1 (by rw [he]; exact h2) hab hlow hhigh
  unfold pairPowerMoment
  rw [he] at h
  exact h

#print axioms pairPower_integrable_of_bounded
#print axioms pairPowerMoment_map_similarity
#print axioms pairPowerVariance_normalized_actual
#print axioms pairPowerVariance_normalized_similarity
#print axioms scalarVariance_pos_of_events
#print axioms pairPowerVariance_pos_of_events
end
end PowerDistance
