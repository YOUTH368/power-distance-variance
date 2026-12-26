/- SPDX-License-Identifier: MIT -/
import PowerDistanceFourierFubini
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set
variable {α : Type*} [MeasurableSpace α]

def projectedPowerKernel (f : α → ℝ) (q : ℝ) (z : α×α) :=
  |f z.1-f z.2|^q

def weightedOscillatoryKernel (K : ℝ → ℝ) (f : α → ℝ) (q t : ℝ) (z : α×α) :=
  K (t*(f z.1-f z.2))*t^(-q-1)

theorem signedWeightedEnergy_eq (μ ν : Measure α) (K : ℝ → ℝ)
    (f : α → ℝ) (q t : ℝ) :
    signedKernelEnergy μ ν (weightedOscillatoryKernel K f q t) =
      signedKernelEnergy μ ν (fun z => K (t*(f z.1-f z.2)))*t^(-q-1) := by
  unfold signedKernelEnergy crossEnergy weightedOscillatoryKernel
  rw [integral_mul_const,integral_mul_const,integral_mul_const]
  ring

theorem weightedOscillatoryExpectation_integrable (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (f : α → ℝ) (hf : Measurable f)
    (hpow : Integrable (projectedPowerKernel f q) (μ.prod ν)) :
    IntegrableOn (fun t => ∫ z, weightedOscillatoryKernel K f q t z ∂(μ.prod ν)) (Ioi 0) := by
  have hw : Measurable (fun z : α×α => f z.1-f z.2) :=
    (hf.comp measurable_fst).sub (hf.comp measurable_snd)
  have h := halflineKernel_expectation_integrable (μ.prod ν) K hKcont hKn hKeven hK0 hq hi
    (fun z : α×α => f z.1-f z.2) hw hpow
  apply h.congr
  exact Filter.Eventually.of_forall (fun t => by
    unfold weightedOscillatoryKernel
    exact (integral_mul_const (t^(-q-1)) (fun z : α×α => K (t*(f z.1-f z.2)))).symm)

theorem weightedOscillatoryExpectation_eq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (f : α → ℝ) (hf : Measurable f)
    (hpow : Integrable (projectedPowerKernel f q) (μ.prod ν)) :
    (∫ z, projectedPowerKernel f q z ∂(μ.prod ν))*halflineKernelIntegral K q =
      ∫ t in Ioi (0:ℝ), ∫ z, weightedOscillatoryKernel K f q t z ∂(μ.prod ν) := by
  have hw : Measurable (fun z : α×α => f z.1-f z.2) :=
    (hf.comp measurable_fst).sub (hf.comp measurable_snd)
  unfold projectedPowerKernel
  rw [halflineKernel_expectation (μ.prod ν) K hKcont hKn hKeven hK0 hq hi
    (fun z : α×α => f z.1-f z.2) hw hpow]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    unfold weightedOscillatoryKernel
    exact (integral_mul_const (t^(-q-1)) (fun z : α×α => K (t*(f z.1-f z.2)))).symm)

/-- Exact Fourier representation of the actual signed projected-power
energy, with no Fubini hypothesis left over beyond finite q-moments. -/
theorem signedPowerEnergy_fourier_eq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : ℝ → ℝ) (hKcont : Continuous K) (hKn : ∀ x, 0 ≤ K x)
    (hKeven : ∀ x, K (-x)=K x) (hK0 : K 0=0)
    {q : ℝ} (hq : 0 < q)
    (hi : IntegrableOn (fun t : ℝ => K t*t^(-q-1)) (Ioi 0))
    (f : α → ℝ) (hf : Measurable f)
    (hμμ : Integrable (projectedPowerKernel f q) (μ.prod μ))
    (hνν : Integrable (projectedPowerKernel f q) (ν.prod ν))
    (hμν : Integrable (projectedPowerKernel f q) (μ.prod ν)) :
    signedKernelEnergy μ ν (projectedPowerKernel f q)*halflineKernelIntegral K q =
      ∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν (weightedOscillatoryKernel K f q t) := by
  rw [signedEnergy_integral_eq μ ν (volume.restrict (Ioi 0)) (weightedOscillatoryKernel K f q)
    (weightedOscillatoryExpectation_integrable μ μ K hKcont hKn hKeven hK0 hq hi f hf hμμ)
    (weightedOscillatoryExpectation_integrable ν ν K hKcont hKn hKeven hK0 hq hi f hf hνν)
    (weightedOscillatoryExpectation_integrable μ ν K hKcont hKn hKeven hK0 hq hi f hf hμν)]
  rw [← weightedOscillatoryExpectation_eq μ μ K hKcont hKn hKeven hK0 hq hi f hf hμμ,
    ← weightedOscillatoryExpectation_eq ν ν K hKcont hKn hKeven hK0 hq hi f hf hνν,
    ← weightedOscillatoryExpectation_eq μ ν K hKcont hKn hKeven hK0 hq hi f hf hμν]
  unfold signedKernelEnergy crossEnergy
  ring

/-- Actual conditional negative type of one-dimensional power distances
for 0<q<2. No cross-energy sign or Fourier constant is assumed. -/
theorem projectedPowerEnergy_nonpos (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) {q : ℝ} (h0 : 0 < q) (h2 : q < 2)
    (hμμ : Integrable (projectedPowerKernel f q) (μ.prod μ))
    (hνν : Integrable (projectedPowerKernel f q) (ν.prod ν))
    (hμν : Integrable (projectedPowerKernel f q) (μ.prod ν)) :
    signedKernelEnergy μ ν (projectedPowerKernel f q) ≤ 0 := by
  have he := signedPowerEnergy_fourier_eq μ ν lowerScalarKernel
    (continuous_const.sub Real.continuous_cos) (fun x => (lowerScalarKernel_bounds x).1)
    (by intro x; simp [lowerScalarKernel]) (by simp [lowerScalarKernel])
    h0 (lowerScalarKernel_integrable h0 h2) f hf hμμ hνν hμν
  have hn : (∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν
      (weightedOscillatoryKernel lowerScalarKernel f q t)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [signedWeightedEnergy_eq]
    change signedKernelEnergy μ ν (lowCosKernel f t)*t^(-q-1) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (signedLowCosEnergy_nonpos μ ν f hf t)
      (Real.rpow_nonneg ht.le _)
  rw [← he] at hn
  exact nonpos_of_mul_nonpos_left hn (lowerFourierConstant_pos h0 h2)

/-- Actual conditional positive type for 2<q<4 in one-dimensional
projections, under equal means and finite power and quadratic moments. -/
theorem projectedPowerEnergy_nonneg (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) {q : ℝ} (h2 : 2 < q) (h4 : q < 4)
    (hμμ : Integrable (projectedPowerKernel f q) (μ.prod μ))
    (hνν : Integrable (projectedPowerKernel f q) (ν.prod ν))
    (hμν : Integrable (projectedPowerKernel f q) (μ.prod ν))
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hμ2 : Integrable (fun x => f x^2) μ) (hν2 : Integrable (fun x => f x^2) ν)
    (hmean : (∫ x, f x ∂μ)=(∫ x, f x ∂ν)) :
    0 ≤ signedKernelEnergy μ ν (projectedPowerKernel f q) := by
  have hc : Continuous upperScalarKernel := by unfold upperScalarKernel; fun_prop
  have he := signedPowerEnergy_fourier_eq μ ν upperScalarKernel
    hc (fun x => (upperScalarKernel_bounds x).1)
    (by intro x; simp [upperScalarKernel]) (by simp [upperScalarKernel])
    (show 0 < q by linarith) (upperScalarKernel_integrable h2 h4) f hf hμμ hνν hμν
  have hn : 0 ≤ (∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν
      (weightedOscillatoryKernel upperScalarKernel f q t)) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [signedWeightedEnergy_eq]
    have hk : (fun z : α×α => upperScalarKernel (t*(f z.1-f z.2))) =
        highCosKernel f t := by
      funext z
      unfold upperScalarKernel highCosKernel cosDiff quadDiff
      ring
    rw [hk]
    exact mul_nonneg (signedHighCosEnergy_nonneg μ ν f hf t hμ hν hμ2 hν2 hmean)
      (Real.rpow_nonneg ht.le _)
  rw [← he] at hn
  exact nonneg_of_mul_nonneg_left hn (upperFourierConstant_pos h2 h4)

#print axioms signedWeightedEnergy_eq
#print axioms weightedOscillatoryExpectation_integrable
#print axioms weightedOscillatoryExpectation_eq
#print axioms signedPowerEnergy_fourier_eq
#print axioms projectedPowerEnergy_nonpos
#print axioms projectedPowerEnergy_nonneg
end
end PowerDistance
