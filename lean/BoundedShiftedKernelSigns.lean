/- SPDX-License-Identifier: MIT -/
import PowerDistanceShiftedLaplaceGroup
import PowerDistanceClosedStarFinal
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem boundedCentered_squared_signedEnergy_zero (hd : 2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t : ℝ} (hr : 0≤r) (ht : 0≤t)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hcμ : (∫ x:E,x ∂μ)=0) (hcν : (∫ x:E,x ∂ν)=0) :
    signedKernelEnergy μ ν (fun p:E×E => dist p.1 p.2^2)=0 := by
  have hlo := (boundedCenteredPowerEnergySigns_actual hd (p:=2) (by norm_num) le_rfl
    μ ν r t hr ht hμ hν hcμ hcν).1
  have hhi := (boundedCenteredPowerEnergySigns_actual hd (p:=1) le_rfl (by norm_num)
    μ ν r t hr ht hμ hν hcμ hcν).2
  rw [mul_one] at hhi
  have hzero := le_antisymm hlo hhi
  change signedKernelEnergy μ ν (fun p:E×E => dist p.1 p.2^(2:ℝ))=0 at hzero
  simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using hzero

theorem boundedLaws_shiftedPower_integrable
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a q : ℝ} (ha : 0≤a) (hq : 0≤q)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t) :
    Integrable (shiftedPowerKernel E a q) (μ.prod ν) := by
  have hc : Continuous (shiftedPowerKernel E a q) := by
    unfold shiftedPowerKernel shiftedSquare
    exact (continuous_const.add (continuous_dist.pow 2)).rpow_const fun _ => Or.inr hq
  apply Integrable.of_bound hc.aestronglyMeasurable ((a+(r+t)^2)^q)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).tendsto_ae.eventually hμ,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).tendsto_ae.eventually hν] with z hz hz'
  have hd : dist z.1 z.2≤r+t := by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add hz hz')
  unfold shiftedPowerKernel shiftedSquare
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow (by positivity) (add_le_add_right (pow_le_pow_left₀ dist_nonneg hd 2) _) hq

/-- Equal zero centroids discharge the shifted-square energy premise. -/
theorem boundedCentered_shiftedSquare_energy_zero (hd : 2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a : ℝ} (hr : 0≤r) (ht : 0≤t)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hcμ : (∫ x:E,x ∂μ)=0) (hcν : (∫ x:E,x ∂ν)=0) :
    signedKernelEnergy μ ν (shiftedSquare E a)=0 := by
  have hi (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {R T : ℝ}
      (hR : 0≤R) (hT : 0≤T) (hα : ∀ᵐ x ∂α, ‖x‖≤R) (hβ : ∀ᵐ x ∂β, ‖x‖≤T) :
      Integrable (fun z:E×E => dist z.1 z.2^2) (α.prod β) := by
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using
      boundedLaws_pairPower_integrable α β hR hT (show (0:ℝ)≤2 by norm_num) hα hβ
  unfold shiftedSquare
  rw [signedEnergy_add μ ν (fun _ : E×E => a) (fun z => dist z.1 z.2^2)
    (integrable_const a) (integrable_const a) (integrable_const a)
    (hi μ μ hr hr hμ hμ) (hi ν ν ht ht hν hν) (hi μ ν hr ht hμ hν),
    signedEnergy_const, boundedCentered_squared_signedEnergy_zero hd μ ν hr ht hμ hν hcμ hcν,
    add_zero]

/-- The low energy of the actual shifted-and-centered power observable
is nonpositive for bounded centered laws and p∈[1,2]. -/
theorem boundedCentered_shiftedObservable_nonpos (hd : 2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r t a p : ℝ} (hr : 0≤r) (ht : 0≤t) (ha : 0≤a) (hp1 : 1≤p) (hp2 : p≤2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤r) (hν : ∀ᵐ x ∂ν, ‖x‖≤t)
    (hcμ : (∫ x:E,x ∂μ)=0) (hcν : (∫ x:E,x ∂ν)=0) :
    signedKernelEnergy μ ν (fun z:E×E => (a+dist z.1 z.2^2)^(p/2)-a^(p/2))≤0 := by
  have hq : 0≤p/2 := by linarith
  have hi1 := boundedLaws_shiftedPower_integrable μ μ ha hq hμ hμ
  have hi2 := boundedLaws_shiftedPower_integrable ν ν ha hq hν hν
  have hi3 := boundedLaws_shiftedPower_integrable μ ν ha hq hμ hν
  change signedKernelEnergy μ ν (fun z => shiftedPowerKernel E a (p/2) z-a^(p/2))≤0
  rw [signedEnergy_sub μ ν _ _ hi1 hi2 hi3 (integrable_const _) (integrable_const _) (integrable_const _),
    signedEnergy_const,sub_zero]
  rcases lt_or_eq_of_le hp2 with hp | hp
  · exact shiftedPowerEnergy_nonpos E μ ν ha (by linarith) (by linarith) hi1 hi2 hi3
  · rw [hp,show (2:ℝ)/2=1 by norm_num]
    have he : shiftedPowerKernel E a 1=shiftedSquare E a := by funext z; simp [shiftedPowerKernel]
    rw [he,boundedCentered_shiftedSquare_energy_zero hd μ ν hr ht hμ hν hcμ hcν]

#print axioms boundedCentered_squared_signedEnergy_zero
#print axioms boundedLaws_shiftedPower_integrable
#print axioms boundedCentered_shiftedSquare_energy_zero
#print axioms boundedCentered_shiftedObservable_nonpos
end
end PowerDistance
