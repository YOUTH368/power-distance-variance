/- SPDX-License-Identifier: MIT -/
import PowerDistanceAmbientEnergy
set_option warningAsError true
namespace PowerDistance
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ambientPowerEnergy_two_zero (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (e : E) (he : ‖e‖=1) (hd : 2 ≤ Module.finrank ℝ E)
    (hμμ : Integrable (fun p : E×E => dist p.1 p.2^(2:ℝ)) (μ.prod μ))
    (hνν : Integrable (fun p : E×E => dist p.1 p.2^(2:ℝ)) (ν.prod ν))
    (hμν : Integrable (fun p : E×E => dist p.1 p.2^(2:ℝ)) (μ.prod ν))
    (hμ : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ) μ)
    (hν : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ) ν)
    (hμ2 : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ^2) μ)
    (hν2 : ∀ z : E, Integrable (fun x => ⟪x,z⟫_ℝ^2) ν)
    (hm : ∀ z : E, (∫ x, ⟪x,z⟫_ℝ ∂μ)=(∫ x, ⟪x,z⟫_ℝ ∂ν)) :
    signedKernelEnergy μ ν (fun p : E×E => dist p.1 p.2^(2:ℝ)) = 0 := by
  have hn : (∫ z in closedBall (0:E) 1,
      signedKernelEnergy μ ν (directionalPowerKernel E 2 z)) = 0 := by
    calc
      _ = ∫ _ : E in closedBall (0:E) 1, (0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [directionalPowerKernel_eq]
        exact projectedPowerEnergy_two_zero μ ν (fun x => ⟪x,z⟫_ℝ)
          (hμ z) (hν z) (hμ2 z) (hν2 z) (hm z)
      _ = _ := integral_zero _ _
  rw [← ambientEnergy_directional_eq E μ ν (by norm_num) e he hμμ hνν hμν] at hn
  exact (mul_eq_zero.mp hn).resolve_right (ne_of_gt (ballDirectionMoment_pos e he hd 2 (by norm_num)))

theorem ambientPowerEnergy_four_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (e : E) (he : ‖e‖=1) (hd : 2 ≤ Module.finrank ℝ E)
    (hμμ : Integrable (fun p : E×E => dist p.1 p.2^(4:ℝ)) (μ.prod μ))
    (hνν : Integrable (fun p : E×E => dist p.1 p.2^(4:ℝ)) (ν.prod ν))
    (hμν : Integrable (fun p : E×E => dist p.1 p.2^(4:ℝ)) (μ.prod ν))
    (hμ : ∀ z : E, FourthMoments μ (fun x => ⟪x,z⟫_ℝ))
    (hν : ∀ z : E, FourthMoments ν (fun x => ⟪x,z⟫_ℝ))
    (hm : ∀ z : E, (∫ x, ⟪x,z⟫_ℝ ∂μ)=(∫ x, ⟪x,z⟫_ℝ ∂ν)) :
    0 ≤ signedKernelEnergy μ ν (fun p : E×E => dist p.1 p.2^(4:ℝ)) := by
  have hn : 0 ≤ (∫ z in closedBall (0:E) 1,
      signedKernelEnergy μ ν (directionalPowerKernel E 4 z)) := by
    apply integral_nonneg_of_ae
    filter_upwards [] with z
    rw [directionalPowerKernel_eq]
    exact projectedPowerEnergy_four_nonneg μ ν (fun x => ⟪x,z⟫_ℝ)
      (hμ z) (hν z) (hm z)
  rw [← ambientEnergy_directional_eq E μ ν (by norm_num) e he hμμ hνν hμν] at hn
  exact nonneg_of_mul_nonneg_left hn (ballDirectionMoment_pos e he hd 4 (by norm_num))

#print axioms ambientPowerEnergy_two_zero
#print axioms ambientPowerEnergy_four_nonneg
end
end PowerDistance
