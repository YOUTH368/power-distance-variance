/- SPDX-License-Identifier: MIT -/
import BallDirectionMoment
import PowerDistanceFourierEnergy
set_option warningAsError true
namespace PowerDistance
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal Pointwise InnerProductSpace BigOperators
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def directionalPowerKernel (q : ℝ) (z : E) (p : E×E) : ℝ :=
  |⟪p.1-p.2,z⟫_ℝ|^q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem directionalPowerKernel_eq (q : ℝ) (z : E) :
    directionalPowerKernel E q z = projectedPowerKernel (fun x : E => ⟪x,z⟫_ℝ) q := by
  funext p
  simp only [directionalPowerKernel,projectedPowerKernel,inner_sub_left]

theorem directionalPowerKernel_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 ≤ q) (z : E)
    (hpow : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    Integrable (directionalPowerKernel E q z) (μ.prod ν) := by
  have hc : Continuous (directionalPowerKernel E q z) := by
    unfold directionalPowerKernel
    exact ((continuous_fst.sub continuous_snd).inner continuous_const).abs.rpow_const (fun _ => Or.inr hq)
  apply (hpow.const_mul (‖z‖^q)).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  unfold directionalPowerKernel
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ (‖p.1-p.2‖*‖z‖)^q := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hq
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),dist_eq_norm,mul_comm]

/-- Actual joint product of the pair law and Haar unit-ball directions; no directional
Fubini integrability assumption is needed beyond the distance power moment. -/
theorem ballDirectional_product_integrable (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 ≤ q)
    (hpow : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    Integrable (fun x : (E×E)×E => directionalPowerKernel E q x.2 x.1)
      ((μ.prod ν).prod (volume.restrict (closedBall (0:E) 1))) := by
  let : IsFiniteMeasure (volume.restrict (closedBall (0:E) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hc : Continuous (fun x : (E×E)×E => directionalPowerKernel E q x.2 x.1) := by
    unfold directionalPowerKernel
    have h : Continuous (fun x : (E×E)×E => ⟪x.1.1-x.1.2,x.2⟫_ℝ) := by fun_prop
    exact h.abs.rpow_const (fun _ => Or.inr hq)
  have hdom := hpow.mul_prod (integrable_const (1:ℝ) :
    Integrable (fun _ : E => (1:ℝ)) (volume.restrict (closedBall (0:E) 1)))
  apply hdom.mono' hc.aestronglyMeasurable
  have hunit : ∀ᵐ z ∂(volume.restrict (closedBall (0:E) 1)), ‖z‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    simpa [mem_closedBall,dist_zero_right] using hz
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ.prod ν) (ν:=volume.restrict (closedBall (0:E) 1))).ae hunit] with x hx
  unfold directionalPowerKernel
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ (‖x.1.1-x.1.2‖*‖x.2‖)^q := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hq
    _ ≤ (‖x.1.1-x.1.2‖*1)^q := Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hq
    _ = _ := by rw [mul_one,dist_eq_norm,mul_one]

theorem ballDirectional_expectation_integrable (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 ≤ q)
    (hpow : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    Integrable (fun z : E => ∫ p, directionalPowerKernel E q z p ∂(μ.prod ν))
      (volume.restrict (closedBall (0:E) 1)) :=
  (ballDirectional_product_integrable E μ ν hq hpow).integral_prod_right

/-- Actual norm power moment equals the integral of directional power
moments divided by the positive sphere constant; proof uses actual Fubini. -/
theorem ballDirectional_expectation_eq (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q)
    (e : E) (he : ‖e‖=1)
    (hpow : Integrable (fun p : E×E => dist p.1 p.2^q) (μ.prod ν)) :
    pairPowerCross μ ν q * ballDirectionMoment q e =
      ∫ z : E, ∫ p, directionalPowerKernel E q z p ∂(μ.prod ν) ∂(volume.restrict (closedBall (0:E) 1)) := by
  unfold pairPowerCross
  rw [← integral_mul_const]
  calc
    _ = ∫ p : E×E, (∫ z : E, directionalPowerKernel E q z p ∂(volume.restrict (closedBall (0:E) 1))) ∂(μ.prod ν) := by
      apply integral_congr_ae
      filter_upwards [] with p
      unfold directionalPowerKernel
      change dist p.1 p.2^q*ballDirectionMoment q e = ballDirectionMoment q (p.1-p.2)
      rw [ballDirectionMoment_formula e he q hq (p.1-p.2),dist_eq_norm]
    _ = _ := integral_integral_swap (ballDirectional_product_integrable E μ ν hq.le hpow)

#print axioms directionalPowerKernel_eq
#print axioms directionalPowerKernel_integrable
#print axioms ballDirectional_product_integrable
#print axioms ballDirectional_expectation_integrable
#print axioms ballDirectional_expectation_eq
end
end PowerDistance
