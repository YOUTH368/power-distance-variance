/- SPDX-License-Identifier: MIT -/
import StrictGaussianEnergy
import BoundedShiftedKernelSigns
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace
noncomputable section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lowerLaplace_shifted_energy_strict (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hne : μ≠ν) {a : ℝ} (ha : 0≤a) {t : ℝ} (ht : 0<t) :
    signedKernelEnergy μ ν (fun z => lowerLaplaceKernel (t*shiftedSquare E a z))<0 := by
  have hk : (fun z => lowerLaplaceKernel (t*shiftedSquare E a z)) =
      (fun z => (1:ℝ)-gaussianNormKernel E t z*Real.exp (-t*a)) := by
    funext z
    unfold lowerLaplaceKernel
    rw [abs_of_nonneg (mul_nonneg ht.le (shiftedSquare_nonneg E ha z))]
    unfold shiftedSquare gaussianNormKernel
    rw [show - (t*(a+dist z.1 z.2^2)) = -t*dist z.1 z.2^2 + -t*a by ring, Real.exp_add]
  rw [hk,signedEnergy_sub μ ν _ _ (integrable_const _) (integrable_const _) (integrable_const _)
    (shiftedExp_integrable E μ μ a ht.le) (shiftedExp_integrable E ν ν a ht.le)
    (shiftedExp_integrable E μ ν a ht.le),signedEnergy_const,signedEnergy_mul_const]
  have h := mul_pos (gaussianNorm_signedEnergy_pos E μ ν hne ht) (Real.exp_pos (-t*a))
  linarith

theorem shiftedPowerEnergy_strict (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hne : μ≠ν) {a q : ℝ} (ha : 0≤a) (h0 : 0<q) (h1 : q<1)
    (hi1 : Integrable (shiftedPowerKernel E a q) (μ.prod μ))
    (hi2 : Integrable (shiftedPowerKernel E a q) (ν.prod ν))
    (hi3 : Integrable (shiftedPowerKernel E a q) (μ.prod ν)) :
    signedKernelEnergy μ ν (shiftedPowerKernel E a q)<0 := by
  have heq : (fun z => |shiftedSquare E a z|^q)=shiftedPowerKernel E a q := by
    funext z; unfold shiftedPowerKernel; rw [abs_of_nonneg (shiftedSquare_nonneg E ha z)]
  have h := signedLaplaceEnergy_eq μ ν lowerLaplaceKernel
    (by unfold lowerLaplaceKernel; fun_prop) (fun x => (lowerLaplaceKernel_bounds x).1)
    (by intro x; simp [lowerLaplaceKernel]) (by simp [lowerLaplaceKernel])
    h0 (lowerLaplaceKernel_integrable h0 h1) (shiftedSquare E a)
    (by unfold shiftedSquare; fun_prop) (heq.symm ▸ hi1) (heq.symm ▸ hi2) (heq.symm ▸ hi3)
  rw [heq] at h
  let rho : Measure ℝ := volume.restrict (Ioi 0)
  let f := fun t:ℝ => signedKernelEnergy μ ν (fun z => lowerLaplaceKernel (t*shiftedSquare E a z))*t^(-q-1)
  have hFw (ρ : Measure (E×E)) [SFinite ρ] (hi : Integrable (shiftedPowerKernel E a q) ρ) :
      Integrable (fun t => ∫ z, lowerLaplaceKernel (t*shiftedSquare E a z)*t^(-q-1) ∂ρ) rho := by
    have hh := halflineKernel_expectation_integrable ρ lowerLaplaceKernel
      (by unfold lowerLaplaceKernel; fun_prop) (fun x => (lowerLaplaceKernel_bounds x).1)
      (by intro x; simp [lowerLaplaceKernel]) (by simp [lowerLaplaceKernel])
      h0 (lowerLaplaceKernel_integrable h0 h1) (shiftedSquare E a)
      (by unfold shiftedSquare; fun_prop) (heq.symm ▸ hi)
    apply hh.congr
    filter_upwards [] with t
    exact (integral_mul_const _ _).symm
  have hf : Integrable f rho := by
    have hh := ((hFw (μ.prod μ) hi1).add (hFw (ν.prod ν) hi2)).sub
      ((hFw (μ.prod ν) hi3).const_mul 2)
    apply hh.congr
    filter_upwards [] with t
    dsimp [f]
    simp_rw [integral_mul_const]
    unfold signedKernelEnergy crossEnergy
    ring
  have hneg : ∀ᵐ t ∂rho, f t < 0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact mul_neg_of_neg_of_pos (lowerLaplace_shifted_energy_strict E μ ν hne ha ht) (Real.rpow_pos_of_pos ht _)
  have hpos : 0 < ∫ t, -f t ∂rho := by
    rw [integral_pos_iff_support_of_nonneg_ae (hneg.mono fun _ ht => neg_nonneg.mpr ht.le) hf.neg]
    have hs : rho (Function.support (fun t => -f t)) = rho Set.univ := by
      apply measure_congr
      filter_upwards [hneg] with t ht
      change (-f t ≠ 0) = True
      simp [ht.ne]
    rw [hs]
    exact by simp [rho,Real.volume_Ioi]
  rw [integral_neg] at hpos
  change 0 < -(∫ t in Ioi (0:ℝ), signedKernelEnergy μ ν
      (fun z => lowerLaplaceKernel (t*shiftedSquare E a z))*t^(-q-1)) at hpos
  rw [←h] at hpos
  exact neg_of_mul_neg_left (neg_pos.mp hpos) (lowerLaplaceConstant_pos h0 h1).le

/-- Distinct bounded probability measures have strictly negative shifted-power
signed energy for every positive distance exponent less than two. -/
theorem bounded_shiftedObservable_strict (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hne : μ≠ν)
    {r t a p : ℝ} (ha : 0≤a) (hp0 : 0<p) (hp2 : p<2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t) :
    signedKernelEnergy μ ν (fun z : E×E => (a+dist z.1 z.2^2)^(p/2)-a^(p/2))<0 := by
  have hq : 0≤p/2 := by linarith
  have hi1 := boundedLaws_shiftedPower_integrable μ μ ha hq hμ hμ
  have hi2 := boundedLaws_shiftedPower_integrable ν ν ha hq hν hν
  have hi3 := boundedLaws_shiftedPower_integrable μ ν ha hq hμ hν
  change signedKernelEnergy μ ν (fun z => shiftedPowerKernel E a (p/2) z-a^(p/2))<0
  rw [signedEnergy_sub μ ν _ _ hi1 hi2 hi3 (integrable_const _) (integrable_const _) (integrable_const _),
    signedEnergy_const,sub_zero]
  exact shiftedPowerEnergy_strict E μ ν hne ha (by linarith) (by linarith) hi1 hi2 hi3

#print axioms lowerLaplace_shifted_energy_strict
#print axioms shiftedPowerEnergy_strict
#print axioms bounded_shiftedObservable_strict
end
end PowerDistance
