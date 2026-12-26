/- SPDX-License-Identifier: MIT -/
import PowerDistanceBallDirectionalEnergy
import PowerDistanceEndpointEnergy
set_option warningAsError true
namespace PowerDistance
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ambientEnergy_directional_eq (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q) (e : E) (he : ‖e‖=1)
    (hμμ : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod μ))
    (hνν : Integrable (fun p : E×E => dist p.1 p.2^q) (ν.prod ν))
    (hμν : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    signedKernelEnergy μ ν (fun p : E×E => dist p.1 p.2^q)*ballDirectionMoment q e =
      ∫ z in closedBall (0:E) 1, signedKernelEnergy μ ν (directionalPowerKernel E q z) := by
  rw [signedEnergy_integral_eq μ ν (volume.restrict (closedBall (0:E) 1))
    (directionalPowerKernel E q)
    (ballDirectional_expectation_integrable E μ μ hq.le hμμ)
    (ballDirectional_expectation_integrable E ν ν hq.le hνν)
    (ballDirectional_expectation_integrable E μ ν hq.le hμν)]
  rw [← ballDirectional_expectation_eq E μ μ hq e he hμμ,
    ← ballDirectional_expectation_eq E ν ν hq e he hνν,
    ← ballDirectional_expectation_eq E μ ν hq e he hμν]
  unfold signedKernelEnergy crossEnergy pairPowerCross
  ring

theorem ambientPowerEnergy_nonpos (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q) (h2 : q < 2)
    (e : E) (he : ‖e‖=1) (hd : 2 ≤ Module.finrank ℝ E)
    (hμμ : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod μ))
    (hνν : Integrable (fun p : E×E => dist p.1 p.2^q) (ν.prod ν))
    (hμν : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    signedKernelEnergy μ ν (fun p : E×E => dist p.1 p.2^q) ≤ 0 := by
  have hn : (∫ z in closedBall (0:E) 1,
      signedKernelEnergy μ ν (directionalPowerKernel E q z)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [] with z
    rw [directionalPowerKernel_eq]
    exact projectedPowerEnergy_nonpos μ ν (fun x => ⟪x,z⟫_ℝ) (by fun_prop) hq h2
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E μ μ hq.le z hμμ)
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E ν ν hq.le z hνν)
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E μ ν hq.le z hμν)
  rw [← ambientEnergy_directional_eq E μ ν hq e he hμμ hνν hμν] at hn
  exact nonpos_of_mul_nonpos_left hn (ballDirectionMoment_pos e he hd q hq)

theorem ambientPowerEnergy_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q : ℝ} (h2 : 2 < q) (h4 : q < 4)
    (e : E) (he : ‖e‖=1) (hd : 2 ≤ Module.finrank ℝ E)
    (hμμ : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod μ))
    (hνν : Integrable (fun p : E×E => dist p.1 p.2^q) (ν.prod ν))
    (hμν : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν))
    (hμ : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ) μ)
    (hν : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ) ν)
    (hμ2 : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ^2) μ)
    (hν2 : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ^2) ν)
    (hm : ∀ z : E, (∫ x, ⟪x,z⟫_ℝ ∂μ)=(∫ x, ⟪x,z⟫_ℝ ∂ν)) :
    0 ≤ signedKernelEnergy μ ν (fun p : E×E => dist p.1 p.2^q) := by
  have hq : 0 < q := by linarith
  have hn : 0 ≤ (∫ z in closedBall (0:E) 1,
      signedKernelEnergy μ ν (directionalPowerKernel E q z)) := by
    apply integral_nonneg_of_ae
    filter_upwards [] with z
    rw [directionalPowerKernel_eq]
    exact projectedPowerEnergy_nonneg μ ν (fun x => ⟪x,z⟫_ℝ) (by fun_prop) h2 h4
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E μ μ hq.le z hμμ)
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E ν ν hq.le z hνν)
      (directionalPowerKernel_eq E q z ▸ directionalPowerKernel_integrable E μ ν hq.le z hμν)
      (hμ z) (hν z) (hμ2 z) (hν2 z) (hm z)
  rw [← ambientEnergy_directional_eq E μ ν hq e he hμμ hνν hμν] at hn
  exact nonneg_of_mul_nonneg_left hn (ballDirectionMoment_pos e he hd q hq)

#print axioms ambientEnergy_directional_eq
#print axioms ambientPowerEnergy_nonpos
#print axioms ambientPowerEnergy_nonneg
end
end PowerDistance
