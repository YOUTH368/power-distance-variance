/- SPDX-License-Identifier: MIT -/
import PowerDistanceCosEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

def quadDiff (f : α → ℝ) (z : α×α) : ℝ := (f z.1-f z.2)^2

omit [MeasurableSpace α] in
theorem quadDiff_expand (f : α → ℝ) :
    quadDiff f = fun z => f z.1^2*1+1*f z.2^2-2*(f z.1*f z.2) := by
  funext z
  unfold quadDiff
  ring

theorem quadDiff_integrable (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν) :
    Integrable (quadDiff f) (μ.prod ν) := by
  rw [quadDiff_expand]
  have h1 := hμ2.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) ν)
  have h2 := (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) μ).mul_prod hν2
  have h3 := (hμ.mul_prod hν).const_mul 2
  exact (h1.add h2).sub h3

theorem quadDiff_integral (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν) :
    ∫ z, quadDiff f z ∂(μ.prod ν) =
      (∫ x, f x^2 ∂μ)+(∫ x, f x^2 ∂ν)-2*(∫ x, f x ∂μ)*(∫ x, f x ∂ν) := by
  rw [quadDiff_expand]
  have h1 := hμ2.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) ν)
  have h2 := (integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) μ).mul_prod hν2
  have h3 := (hμ.mul_prod hν).const_mul 2
  have hs := integral_sub (h1.add h2) h3
  change (∫ z : α×α, f z.1^2*1+1*f z.2^2-2*(f z.1*f z.2) ∂(μ.prod ν)) =
    (∫ z : α×α, f z.1^2*1+1*f z.2^2 ∂(μ.prod ν))-
    (∫ z : α×α, 2*(f z.1*f z.2) ∂(μ.prod ν)) at hs
  rw [hs]
  have ha := integral_add h1 h2
  change (∫ z : α×α, f z.1^2*1+1*f z.2^2 ∂(μ.prod ν)) =
    (∫ z : α×α, f z.1^2*1 ∂(μ.prod ν))+
    (∫ z : α×α, 1*f z.2^2 ∂(μ.prod ν)) at ha
  rw [ha,show (∫ z : α×α, 2*(f z.1*f z.2) ∂(μ.prod ν)) =
    2*(∫ z : α×α, f z.1*f z.2 ∂(μ.prod ν)) from integral_const_mul _ _]
  rw [show (∫ z : α×α, f z.1^2*1 ∂(μ.prod ν)) =
    (∫ x, f x^2 ∂μ)*(∫ _ : α, (1:ℝ) ∂ν) from integral_prod_mul (fun x => f x^2) (fun _ : α => (1:ℝ))]
  rw [show (∫ z : α×α, 1*f z.2^2 ∂(μ.prod ν)) =
    (∫ _ : α, (1:ℝ) ∂μ)*(∫ x, f x^2 ∂ν) from integral_prod_mul (fun _ : α => (1:ℝ)) (fun x => f x^2)]
  rw [show (∫ z : α×α, f z.1*f z.2 ∂(μ.prod ν)) =
    (∫ x, f x ∂μ)*(∫ x, f x ∂ν) from integral_prod_mul f f]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_one,one_mul]
  ring

/-- The signed quadratic kernel energy vanishes exactly when the scalar
first moments agree. -/
theorem signedQuadEnergy_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν) :
    signedKernelEnergy μ ν (quadDiff f) =
      -2*((∫ x, f x ∂μ)-(∫ x, f x ∂ν))^2 := by
  unfold signedKernelEnergy crossEnergy
  rw [quadDiff_integral μ μ f hμ hμ hμ2 hμ2,
    quadDiff_integral ν ν f hν hν hν2 hν2,quadDiff_integral μ ν f hμ hν hμ2 hν2]
  ring

def highCosKernel (f : α → ℝ) (t : ℝ) (z : α×α) :=
  cosDiff f t z - 1 + (t^2/2)*quadDiff f z

theorem highCosKernel_integral (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν) :
    ∫ z, highCosKernel f t z ∂(μ.prod ν) =
      (∫ z, cosDiff f t z ∂(μ.prod ν))-1+(t^2/2)*(∫ z, quadDiff f z ∂(μ.prod ν)) := by
  unfold highCosKernel
  have hc := cosDiff_integrable μ ν f hf t
  have hconst : Integrable (fun _ : α×α => (1:ℝ)) (μ.prod ν) := integrable_const _
  have hq := (quadDiff_integrable μ ν f hμ hν hμ2 hν2).const_mul (t^2/2)
  have ha := integral_add (hc.sub hconst) hq
  change (∫ z, cosDiff f t z-1+(t^2/2)*quadDiff f z ∂(μ.prod ν)) =
    (∫ z, cosDiff f t z-1 ∂(μ.prod ν))+(∫ z, (t^2/2)*quadDiff f z ∂(μ.prod ν)) at ha
  rw [ha]
  have hs := integral_sub hc hconst
  change (∫ z, cosDiff f t z-1 ∂(μ.prod ν)) =
    (∫ z, cosDiff f t z ∂(μ.prod ν))-(∫ _ : α×α, (1:ℝ) ∂(μ.prod ν)) at hs
  rw [hs,integral_const_mul,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- Exact positive-type sign of the corrected cosine kernel under
equal scalar first moments. -/
theorem signedHighCosEnergy_nonneg (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (t : ℝ)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν)
    (hmean : (∫ x, f x ∂μ)=(∫ x, f x ∂ν)) :
    0 ≤ signedKernelEnergy μ ν (highCosKernel f t) := by
  have hc := signedCosEnergy_eq μ ν f hf t
  have hq := signedQuadEnergy_eq μ ν f hμ hν hμ2 hν2
  rw [hmean,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hq
  unfold signedKernelEnergy crossEnergy at hc hq ⊢
  rw [highCosKernel_integral μ μ f hf t hμ hμ hμ2 hμ2,
    highCosKernel_integral ν ν f hf t hν hν hν2 hν2,
    highCosKernel_integral μ ν f hf t hμ hν hμ2 hν2]
  have hqt := congrArg (fun x : ℝ => (t^2/2)*x) hq
  nlinarith only [hc,hqt,sq_nonneg (cosMoment μ f t-cosMoment ν f t),
    sq_nonneg (sinMoment μ f t-sinMoment ν f t)]

#print axioms quadDiff_integrable
#print axioms quadDiff_integral
#print axioms signedQuadEnergy_eq
#print axioms highCosKernel_integral
#print axioms signedHighCosEnergy_nonneg
end
end PowerDistance
