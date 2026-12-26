/- SPDX-License-Identifier: MIT -/
import PowerDistanceGaussianFourier
import PowerDistanceEnergyMixture
set_option warningAsError true
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianCos_product_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : (E×E)×E => gaussianCosKernel E b x.2 x.1)
      ((μ.prod ν).prod volume) := by
  have hdom := (integrable_const (1:ℝ) : Integrable (fun _ : E×E => (1:ℝ)) (μ.prod ν)).mul_prod
    (gaussianWeight_integrable E hb)
  apply hdom.mono' (show Continuous (fun x : (E×E)×E =>
    gaussianCosKernel E b x.2 x.1) by unfold gaussianCosKernel gaussianWeight; fun_prop).aestronglyMeasurable
  filter_upwards [] with x
  change ‖gaussianCosKernel E b x.2 x.1‖ ≤ 1*gaussianWeight E b x.2
  unfold gaussianCosKernel gaussianWeight
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem gaussianCos_expectation_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E => ∫ p, gaussianCosKernel E b v p ∂(μ.prod ν)) :=
  (gaussianCos_product_integrable E μ ν hb).integral_prod_right

theorem gaussianCos_expectation_eq (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b) :
    (∫ p, gaussianNormKernel E (1/(4*b)) p ∂(μ.prod ν))*gaussianMass E b =
      ∫ v:E, ∫ p, gaussianCosKernel E b v p ∂(μ.prod ν) := by
  rw [← integral_mul_const]
  calc
    _ = ∫ p : E×E, (∫ v:E, gaussianCosKernel E b v p) ∂(μ.prod ν) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [gaussianCosKernel_integral E hb p,mul_comm]
    _ = _ := integral_integral_swap (gaussianCos_product_integrable E μ ν hb)

theorem gaussianCos_signedEnergy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (b : ℝ) (v : E) :
    0 ≤ signedKernelEnergy μ ν (gaussianCosKernel E b v) := by
  have hk : gaussianCosKernel E b v = fun p => gaussianWeight E b v *
      cosDiff (fun x : E => ⟪x,v⟫_ℝ) 1 p := by
    funext p
    simp [gaussianCosKernel,cosDiff,inner_sub_left]
  rw [hk]
  unfold signedKernelEnergy crossEnergy
  simp_rw [integral_const_mul]
  have he := signedCosEnergy_eq μ ν (fun x : E => ⟪x,v⟫_ℝ) (by fun_prop) 1
  unfold signedKernelEnergy crossEnergy at he
  calc
    0 ≤ gaussianWeight E b v * ((cosMoment μ (fun x:E => ⟪x,v⟫_ℝ) 1 -
        cosMoment ν (fun x:E => ⟪x,v⟫_ℝ) 1)^2 +
        (sinMoment μ (fun x:E => ⟪x,v⟫_ℝ) 1 - sinMoment ν (fun x:E => ⟪x,v⟫_ℝ) 1)^2) := by
      unfold gaussianWeight
      positivity
    _ = _ := by rw [← he]; ring

theorem gaussianNorm_signedEnergy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    0 ≤ signedKernelEnergy μ ν (gaussianNormKernel E t) := by
  let b := (1:ℝ)/(4*t)
  have hb : 0 < b := by dsimp [b]; positivity
  have htb : 1/(4*b)=t := by dsimp [b]; field_simp
  have h := signedEnergy_integral_eq μ ν volume (gaussianCosKernel E b)
    (gaussianCos_expectation_integrable E μ μ hb)
    (gaussianCos_expectation_integrable E ν ν hb)
    (gaussianCos_expectation_integrable E μ ν hb)
  rw [← gaussianCos_expectation_eq E μ μ hb,
    ← gaussianCos_expectation_eq E ν ν hb,
    ← gaussianCos_expectation_eq E μ ν hb,htb] at h
  have hpos : 0 ≤ ∫ v:E, signedKernelEnergy μ ν (gaussianCosKernel E b v) := by
    apply integral_nonneg_of_ae
    filter_upwards [] with v
    exact gaussianCos_signedEnergy_nonneg E μ ν b v
  rw [h] at hpos
  have he : crossEnergy ((∫ p, gaussianNormKernel E t p ∂(μ.prod μ))*gaussianMass E b)
    ((∫ p, gaussianNormKernel E t p ∂(ν.prod ν))*gaussianMass E b)
    ((∫ p, gaussianNormKernel E t p ∂(μ.prod ν))*gaussianMass E b) =
      signedKernelEnergy μ ν (gaussianNormKernel E t)*gaussianMass E b := by
    unfold signedKernelEnergy crossEnergy
    ring
  rw [he] at hpos
  exact nonneg_of_mul_nonneg_left hpos (gaussianMass_pos E hb)

#print axioms gaussianCos_product_integrable
#print axioms gaussianCos_expectation_integrable
#print axioms gaussianCos_expectation_eq
#print axioms gaussianCos_signedEnergy_nonneg
#print axioms gaussianNorm_signedEnergy_nonneg
end
end PowerDistance
