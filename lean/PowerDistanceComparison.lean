/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace PowerDistance
noncomputable section

/-- Algebraic variance from first and second moments. -/
def momentVariance (D D2 : ℝ) : ℝ := D2-D^2

/-- The exact signed energies are the two unmixed moments minus twice
the cross moment. -/
def crossEnergy (Da Db C : ℝ) : ℝ := Da+Db-2*C

theorem first_compare_cross {Da Db C : ℝ}
    (hC : C ≤ Db) (hE : crossEnergy Da Db C ≤ 0) : Da ≤ Db := by
  unfold crossEnergy at hE
  linarith

theorem second_compare_cross {Da Db C : ℝ}
    (hC : Db ≤ C) (hE : 0 ≤ crossEnergy Da Db C) : Db ≤ Da := by
  unfold crossEnergy at hE
  linarith

/-- Exact variance increment identity with two monotone contributions. -/
theorem momentVariance_sub_eq (Da D2a Db D2b : ℝ) :
    momentVariance Da D2a - momentVariance Db D2b =
      (D2a-D2b)+(Db-Da)*(Db+Da) := by
  unfold momentVariance
  ring

theorem momentVariance_compare {Da D2a Db D2b : ℝ}
    (hna : 0 ≤ Da) (h1 : Da ≤ Db) (h2 : D2b ≤ D2a) :
    momentVariance Db D2b ≤ momentVariance Da D2a := by
  have ht := mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ Db+Da)
  have hs := momentVariance_sub_eq Da D2a Db D2b
  linarith

/-- Direct algebraic interface for the power-distance comparison:
conditional negative energy at p and positive energy at 2p, combined
with cross-moment inequalities, imply variance monotonicity. -/
theorem momentVariance_compare_cross {Da D2a Db D2b Cp C2p : ℝ}
    (hna : 0 ≤ Da) (hCp : Cp ≤ Db) (hEp : crossEnergy Da Db Cp ≤ 0)
    (hC2p : D2b ≤ C2p) (hE2p : 0 ≤ crossEnergy D2a D2b C2p) :
    momentVariance Db D2b ≤ momentVariance Da D2a :=
  momentVariance_compare hna (first_compare_cross hCp hEp) (second_compare_cross hC2p hE2p)

theorem momentVariance_scale (s D D2 : ℝ) :
    momentVariance (s*D) (s^2*D2) = s^2*momentVariance D D2 := by
  unfold momentVariance
  ring

theorem rpow_half_sq {m p : ℝ} (hm : 0 ≤ m) :
    (m^(p/2))^2 = m^p := by
  rw [← Real.rpow_mul_natCast hm]
  congr 1
  push_cast
  ring

/-- Full normalized scalar comparison with m=Q(K)/Q(B): only cross
inequalities, the two energy signs and the stated scaling identities
for the comparison ball are hypotheses. -/
theorem power_variance_normalized_cross {Da D2a Db D2b Dcmp D2cmp Cp C2p m p : ℝ}
    (hm : 0 ≤ m) (hna : 0 ≤ Da)
    (hscale1 : Dcmp = m^(p/2)*Db) (hscale2 : D2cmp = m^p*D2b)
    (hCp : Cp ≤ Dcmp) (hEp : crossEnergy Da Dcmp Cp ≤ 0)
    (hC2p : D2cmp ≤ C2p) (hE2p : 0 ≤ crossEnergy D2a D2cmp C2p) :
    m^p * momentVariance Db D2b ≤ momentVariance Da D2a := by
  have h := momentVariance_compare_cross hna hCp hEp hC2p hE2p
  have hsq := rpow_half_sq (m:=m) (p:=p) hm
  have hs2 : D2cmp=(m^(p/2))^2*D2b := by simpa only [hsq] using hscale2
  rw [hscale1,hs2,momentVariance_scale,hsq] at h
  exact h

/-- At fixed volume, strict positivity of the comparison variance and
m≥1 force m=1 whenever equality with the ball holds. -/
theorem normalized_variance_eq_forces_m_one {m p Va Vb : ℝ}
    (hm : 1 ≤ m) (hp : 0 < p) (hVb : 0 < Vb)
    (hbound : m^p * Vb ≤ Va) (heq : Va=Vb) : m=1 := by
  by_contra hne
  have hlt : (1:ℝ) < m := lt_of_le_of_ne hm (Ne.symm hne)
  have hp' := Real.rpow_lt_rpow (show 0 ≤ (1:ℝ) by norm_num) hlt hp
  rw [Real.one_rpow] at hp'
  have hmul := mul_lt_mul_of_pos_right hp' hVb
  linarith

section ActualMeasure
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

/-- Centered-square variance of an integrable scalar random variable with
integrable square, for a probability measure. -/
theorem integral_centered_square_eq (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) (h2 : Integrable (fun x => f x^2) μ) :
    (∫ x, (f x-(∫ y, f y ∂μ))^2 ∂μ) =
      momentVariance (∫ y, f y ∂μ) (∫ y, f y^2 ∂μ) := by
  let m := ∫ y, f y ∂μ
  change (∫ x, (f x-m)^2 ∂μ) = momentVariance m (∫ y, f y^2 ∂μ)
  have hmul : Integrable (fun x => (2*m)*f x) μ := hf.const_mul _
  have hconst : Integrable (fun _ : α => m^2) μ := integrable_const _
  have he : (fun x => (f x-m)^2) = fun x => f x^2-(2*m)*f x+m^2 := by
    funext x
    ring
  rw [he]
  have hadd := integral_add (h2.sub hmul) hconst
  change (∫ x, f x^2-(2*m)*f x+m^2 ∂μ) =
    (∫ x, f x^2-(2*m)*f x ∂μ)+(∫ _ : α, m^2 ∂μ) at hadd
  rw [hadd]
  have hsub := integral_sub h2 hmul
  change (∫ x, f x^2-(2*m)*f x ∂μ) =
    (∫ x, f x^2 ∂μ)-(∫ x, (2*m)*f x ∂μ) at hsub
  rw [hsub,integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold momentVariance
  change (∫ y, f y^2 ∂μ) - (2*m)*m + m^2 = _
  ring

end ActualMeasure

section Distance
open MeasureTheory
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- Actual independent pair-distance power moment for a probability law. -/
def pairPowerMoment (μ : Measure E) (q : ℝ) : ℝ :=
  ∫ z : E×E, dist z.1 z.2 ^ q ∂(μ.prod μ)

/-- Actual centered-square variance of the pair distance to exponent p. -/
def pairPowerVariance (μ : Measure E) (p : ℝ) : ℝ :=
  ∫ z : E×E, (dist z.1 z.2 ^ p-pairPowerMoment μ p)^2 ∂(μ.prod μ)

/-- Actual cross moment of independent draws from two laws. -/
def pairPowerCross (μ ν : Measure E) (q : ℝ) : ℝ :=
  ∫ z : E×E, dist z.1 z.2 ^ q ∂(μ.prod ν)

theorem pairPowerMoment_nonneg (μ : Measure E) (q : ℝ) : 0 ≤ pairPowerMoment μ q := by
  unfold pairPowerMoment
  exact integral_nonneg (fun z => Real.rpow_nonneg (dist_nonneg) _)

theorem pairPowerVariance_eq (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ)
    (h1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (μ.prod μ))
    (h2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (μ.prod μ)) :
    pairPowerVariance μ p = momentVariance (pairPowerMoment μ p) (pairPowerMoment μ (2*p)) := by
  have he : (fun z : E×E => (dist z.1 z.2 ^ p)^2) =
      fun z : E×E => dist z.1 z.2 ^ (2*p) := by
    funext z
    rw [← Real.rpow_mul_natCast dist_nonneg]
    congr 1
    push_cast
    ring
  unfold pairPowerVariance pairPowerMoment
  have hh := integral_centered_square_eq (μ.prod μ)
    (fun z : E×E => dist z.1 z.2 ^ p) h1 (by rw [he]; exact h2)
  rw [he] at hh
  exact hh

/-- Actual pair-variance comparison once the analytic cross-moment and
kernel-energy signs have been established. This does not assert those
analytic hypotheses for arbitrary laws. -/
theorem pairPowerVariance_compare_cross (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : ℝ)
    (ha1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (μ.prod μ))
    (ha2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (μ.prod μ))
    (hb1 : Integrable (fun z : E×E => dist z.1 z.2 ^ p) (ν.prod ν))
    (hb2 : Integrable (fun z : E×E => dist z.1 z.2 ^ (2*p)) (ν.prod ν))
    (hCp : pairPowerCross μ ν p ≤ pairPowerMoment ν p)
    (hEp : crossEnergy (pairPowerMoment μ p) (pairPowerMoment ν p) (pairPowerCross μ ν p) ≤ 0)
    (hC2p : pairPowerMoment ν (2*p) ≤ pairPowerCross μ ν (2*p))
    (hE2p : 0 ≤ crossEnergy (pairPowerMoment μ (2*p)) (pairPowerMoment ν (2*p))
      (pairPowerCross μ ν (2*p))) :
    pairPowerVariance ν p ≤ pairPowerVariance μ p := by
  rw [pairPowerVariance_eq μ p ha1 ha2,pairPowerVariance_eq ν p hb1 hb2]
  exact momentVariance_compare_cross (pairPowerMoment_nonneg μ p) hCp hEp hC2p hE2p

end Distance

#print axioms first_compare_cross
#print axioms second_compare_cross
#print axioms momentVariance_sub_eq
#print axioms momentVariance_compare_cross
#print axioms rpow_half_sq
#print axioms power_variance_normalized_cross
#print axioms normalized_variance_eq_forces_m_one
#print axioms integral_centered_square_eq
#print axioms pairPowerMoment_nonneg
#print axioms pairPowerVariance_eq
#print axioms pairPowerVariance_compare_cross
end
end PowerDistance
