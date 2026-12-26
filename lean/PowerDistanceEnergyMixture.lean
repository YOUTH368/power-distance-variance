/- SPDX-License-Identifier: MIT -/
import PowerDistanceQuadraticEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The signed three-moment energy commutes with an actual integrable
mixture over frequencies and directions. This is the outer integral
step, not an assumed representation of a power kernel. -/
theorem signedEnergy_integral_eq (μ ν : Measure α) (lam : Measure β)
    (K : β → α×α → ℝ)
    (hμμ : Integrable (fun t => ∫ z, K t z ∂(μ.prod μ)) lam)
    (hνν : Integrable (fun t => ∫ z, K t z ∂(ν.prod ν)) lam)
    (hμν : Integrable (fun t => ∫ z, K t z ∂(μ.prod ν)) lam) :
    (∫ t, signedKernelEnergy μ ν (K t) ∂lam) =
      crossEnergy (∫ t, ∫ z, K t z ∂(μ.prod μ) ∂lam)
        (∫ t, ∫ z, K t z ∂(ν.prod ν) ∂lam)
        (∫ t, ∫ z, K t z ∂(μ.prod ν) ∂lam) := by
  unfold signedKernelEnergy crossEnergy
  have hmul := hμν.const_mul (2:ℝ)
  have hs := integral_sub (hμμ.add hνν) hmul
  change (∫ t, (∫ z, K t z ∂(μ.prod μ))+(∫ z, K t z ∂(ν.prod ν))-
    2*(∫ z, K t z ∂(μ.prod ν)) ∂lam) =
    (∫ t, (∫ z, K t z ∂(μ.prod μ))+(∫ z, K t z ∂(ν.prod ν)) ∂lam)-
    (∫ t, 2*(∫ z, K t z ∂(μ.prod ν)) ∂lam) at hs
  rw [hs]
  have ha := integral_add hμμ hνν
  change (∫ t, (∫ z, K t z ∂(μ.prod μ))+(∫ z, K t z ∂(ν.prod ν)) ∂lam) =
    (∫ t, ∫ z, K t z ∂(μ.prod μ) ∂lam)+(∫ t, ∫ z, K t z ∂(ν.prod ν) ∂lam) at ha
  rw [ha,integral_const_mul]

theorem signedEnergy_mixture_nonpos (μ ν : Measure α) (lam : Measure β)
    (K : β → α×α → ℝ)
    (hμμ : Integrable (fun t => ∫ z, K t z ∂(μ.prod μ)) lam)
    (hνν : Integrable (fun t => ∫ z, K t z ∂(ν.prod ν)) lam)
    (hμν : Integrable (fun t => ∫ z, K t z ∂(μ.prod ν)) lam)
    (hs : ∀ᵐ t ∂lam, signedKernelEnergy μ ν (K t) ≤ 0) :
    crossEnergy (∫ t, ∫ z, K t z ∂(μ.prod μ) ∂lam)
        (∫ t, ∫ z, K t z ∂(ν.prod ν) ∂lam)
        (∫ t, ∫ z, K t z ∂(μ.prod ν) ∂lam) ≤ 0 := by
  rw [← signedEnergy_integral_eq μ ν lam K hμμ hνν hμν]
  exact integral_nonpos_of_ae hs

theorem signedEnergy_mixture_nonneg (μ ν : Measure α) (lam : Measure β)
    (K : β → α×α → ℝ)
    (hμμ : Integrable (fun t => ∫ z, K t z ∂(μ.prod μ)) lam)
    (hνν : Integrable (fun t => ∫ z, K t z ∂(ν.prod ν)) lam)
    (hμν : Integrable (fun t => ∫ z, K t z ∂(μ.prod ν)) lam)
    (hs : ∀ᵐ t ∂lam, 0 ≤ signedKernelEnergy μ ν (K t)) :
    0 ≤ crossEnergy (∫ t, ∫ z, K t z ∂(μ.prod μ) ∂lam)
        (∫ t, ∫ z, K t z ∂(ν.prod ν) ∂lam)
        (∫ t, ∫ z, K t z ∂(μ.prod ν) ∂lam) := by
  rw [← signedEnergy_integral_eq μ ν lam K hμμ hνν hμν]
  exact integral_nonneg_of_ae hs

/-- For an actual measure on arbitrary parameters, a mixture of scalar
projection 1−cos kernels has nonpositive signed energy. This removes any
remaining assumption about the pointwise sign. -/
theorem signedLowCosMixture_nonpos (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lam : Measure β) (f : β → α → ℝ) (freq : β → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hμμ : Integrable (fun t => ∫ z, lowCosKernel (f t) (freq t) z ∂(μ.prod μ)) lam)
    (hνν : Integrable (fun t => ∫ z, lowCosKernel (f t) (freq t) z ∂(ν.prod ν)) lam)
    (hμν : Integrable (fun t => ∫ z, lowCosKernel (f t) (freq t) z ∂(μ.prod ν)) lam) :
    crossEnergy (∫ t, ∫ z, lowCosKernel (f t) (freq t) z ∂(μ.prod μ) ∂lam)
        (∫ t, ∫ z, lowCosKernel (f t) (freq t) z ∂(ν.prod ν) ∂lam)
        (∫ t, ∫ z, lowCosKernel (f t) (freq t) z ∂(μ.prod ν) ∂lam) ≤ 0 :=
  signedEnergy_mixture_nonpos μ ν lam (fun t => lowCosKernel (f t) (freq t)) hμμ hνν hμν
    (Filter.Eventually.of_forall (fun t => signedLowCosEnergy_nonpos μ ν (f t) (hf t) (freq t)))

/-- A mixture of corrected cosine kernels has nonnegative signed energy
under equal first moments in each scalar projection. -/
theorem signedHighCosMixture_nonneg (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lam : Measure β) (f : β → α → ℝ) (freq : β → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hfμ : ∀ t, Integrable (f t) μ) (hfν : ∀ t, Integrable (f t) ν)
    (hfμ2 : ∀ t, Integrable (fun x => f t x ^ 2) μ)
    (hfν2 : ∀ t, Integrable (fun x => f t x ^ 2) ν)
    (hmean : ∀ t, (∫ x, f t x ∂μ)=(∫ x, f t x ∂ν))
    (hμμ : Integrable (fun t => ∫ z, highCosKernel (f t) (freq t) z ∂(μ.prod μ)) lam)
    (hνν : Integrable (fun t => ∫ z, highCosKernel (f t) (freq t) z ∂(ν.prod ν)) lam)
    (hμν : Integrable (fun t => ∫ z, highCosKernel (f t) (freq t) z ∂(μ.prod ν)) lam) :
    0 ≤ crossEnergy (∫ t, ∫ z, highCosKernel (f t) (freq t) z ∂(μ.prod μ) ∂lam)
        (∫ t, ∫ z, highCosKernel (f t) (freq t) z ∂(ν.prod ν) ∂lam)
        (∫ t, ∫ z, highCosKernel (f t) (freq t) z ∂(μ.prod ν) ∂lam) :=
  signedEnergy_mixture_nonneg μ ν lam (fun t => highCosKernel (f t) (freq t)) hμμ hνν hμν
    (Filter.Eventually.of_forall (fun t => signedHighCosEnergy_nonneg μ ν (f t) (hf t) (freq t)
      (hfμ t) (hfν t) (hfμ2 t) (hfν2 t) (hmean t)))

#print axioms signedEnergy_integral_eq
#print axioms signedEnergy_mixture_nonpos
#print axioms signedEnergy_mixture_nonneg
#print axioms signedLowCosMixture_nonpos
#print axioms signedHighCosMixture_nonneg
end
end PowerDistance
