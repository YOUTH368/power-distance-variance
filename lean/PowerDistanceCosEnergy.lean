/- SPDX-License-Identifier: MIT -/
import PowerDistanceComparison
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

/-- Signed energy of a symmetric scalar kernel under the difference of
two probability laws, expressed using the three ordinary product measures. -/
def signedKernelEnergy (μ ν : Measure α) (K : α×α → ℝ) : ℝ :=
  crossEnergy (∫ z, K z ∂(μ.prod μ)) (∫ z, K z ∂(ν.prod ν)) (∫ z, K z ∂(μ.prod ν))

def cosMoment (μ : Measure α) (f : α → ℝ) (t : ℝ) :=
  ∫ x, Real.cos (t*f x) ∂μ

def sinMoment (μ : Measure α) (f : α → ℝ) (t : ℝ) :=
  ∫ x, Real.sin (t*f x) ∂μ

def cosDiff (f : α → ℝ) (t : ℝ) (z : α×α) :=
  Real.cos (t*(f z.1-f z.2))

theorem cosMoment_integrable (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    Integrable (fun x => Real.cos (t*f x)) μ := by
  have hm : Measurable (fun x => Real.cos (t*f x)) :=
    Real.continuous_cos.measurable.comp (measurable_const.mul hf)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _)

theorem sinMoment_integrable (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    Integrable (fun x => Real.sin (t*f x)) μ := by
  have hm : Measurable (fun x => Real.sin (t*f x)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul hf)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _)

omit [MeasurableSpace α] in
theorem cosDiff_expand (f : α → ℝ) (t : ℝ) :
    cosDiff f t = fun z => Real.cos (t*f z.1)*Real.cos (t*f z.2) +
      Real.sin (t*f z.1)*Real.sin (t*f z.2) := by
  funext z
  unfold cosDiff
  rw [mul_sub,Real.cos_sub]

theorem cosDiff_integrable (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    Integrable (cosDiff f t) (μ.prod ν) := by
  rw [cosDiff_expand]
  exact ((cosMoment_integrable μ f hf t).mul_prod (cosMoment_integrable ν f hf t)).add
    ((sinMoment_integrable μ f hf t).mul_prod (sinMoment_integrable ν f hf t))

/-- Actual product-measure cosine moment factorization, rather than a
formal characteristic-function assumption. -/
theorem cosDiff_integral (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    ∫ z, cosDiff f t z ∂(μ.prod ν) =
      cosMoment μ f t*cosMoment ν f t+sinMoment μ f t*sinMoment ν f t := by
  rw [cosDiff_expand]
  have hc := (cosMoment_integrable μ f hf t).mul_prod (cosMoment_integrable ν f hf t)
  have hs := (sinMoment_integrable μ f hf t).mul_prod (sinMoment_integrable ν f hf t)
  have he := integral_add hc hs
  change (∫ z : α×α, Real.cos (t*f z.1)*Real.cos (t*f z.2)+
    Real.sin (t*f z.1)*Real.sin (t*f z.2) ∂(μ.prod ν)) =
    (∫ z : α×α, Real.cos (t*f z.1)*Real.cos (t*f z.2) ∂(μ.prod ν))+
    (∫ z : α×α, Real.sin (t*f z.1)*Real.sin (t*f z.2) ∂(μ.prod ν)) at he
  rw [he]
  change (∫ z : α×α, Real.cos (t*f z.1)*Real.cos (t*f z.2) ∂(μ.prod ν))+
    (∫ z : α×α, Real.sin (t*f z.1)*Real.sin (t*f z.2) ∂(μ.prod ν)) = _
  rw [show (∫ z : α×α, Real.cos (t*f z.1)*Real.cos (t*f z.2) ∂(μ.prod ν)) =
    (∫ x, Real.cos (t*f x) ∂μ)*(∫ x, Real.cos (t*f x) ∂ν) from
      integral_prod_mul (fun x=>Real.cos (t*f x)) (fun x=>Real.cos (t*f x))]
  rw [show (∫ z : α×α, Real.sin (t*f z.1)*Real.sin (t*f z.2) ∂(μ.prod ν)) =
    (∫ x, Real.sin (t*f x) ∂μ)*(∫ x, Real.sin (t*f x) ∂ν) from
      integral_prod_mul (fun x=>Real.sin (t*f x)) (fun x=>Real.sin (t*f x))]
  rfl

theorem signedCosEnergy_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    signedKernelEnergy μ ν (cosDiff f t) =
      (cosMoment μ f t-cosMoment ν f t)^2+(sinMoment μ f t-sinMoment ν f t)^2 := by
  unfold signedKernelEnergy crossEnergy
  rw [cosDiff_integral μ μ f hf t,cosDiff_integral ν ν f hf t,cosDiff_integral μ ν f hf t]
  ring

def lowCosKernel (f : α → ℝ) (t : ℝ) (z : α×α) :=
  1-cosDiff f t z

theorem lowCosKernel_integral (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    ∫ z, lowCosKernel f t z ∂(μ.prod ν) =
      1-(∫ z, cosDiff f t z ∂(μ.prod ν)) := by
  unfold lowCosKernel
  have he := integral_sub (integrable_const (1:ℝ) : Integrable (fun _ : α×α => (1:ℝ)) (μ.prod ν))
    (cosDiff_integrable μ ν f hf t)
  change (∫ z : α×α, 1-cosDiff f t z ∂(μ.prod ν)) =
    (∫ _ : α×α, (1:ℝ) ∂(μ.prod ν))-(∫ z, cosDiff f t z ∂(μ.prod ν)) at he
  rw [he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- Exact negative-type sign for the oscillatory kernel 1−cos(t(fx−fy)). -/
theorem signedLowCosEnergy_nonpos (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ) :
    signedKernelEnergy μ ν (lowCosKernel f t) ≤ 0 := by
  have he := signedCosEnergy_eq μ ν f hf t
  unfold signedKernelEnergy crossEnergy at he ⊢
  rw [lowCosKernel_integral μ μ f hf t,lowCosKernel_integral ν ν f hf t,
    lowCosKernel_integral μ ν f hf t]
  nlinarith [sq_nonneg (cosMoment μ f t-cosMoment ν f t),
    sq_nonneg (sinMoment μ f t-sinMoment ν f t)]

#print axioms cosDiff_integrable
#print axioms cosDiff_integral
#print axioms signedCosEnergy_eq
#print axioms signedLowCosEnergy_nonpos
end
end PowerDistance
