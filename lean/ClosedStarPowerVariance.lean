/- SPDX-License-Identifier: MIT -/
import PowerVolumeMatch
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Only signed norm-power energies remain as an analytic premise.
The two laws have bounded support and vanishing centroid. -/
def BoundedCenteredPowerEnergySigns (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : ℝ) : Prop :=
  ∀ (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (r t : ℝ), 0 ≤ r → 0 ≤ t →
    (∀ᵐ x ∂α, ‖x‖ ≤ r) → (∀ᵐ x ∂β, ‖x‖ ≤ t) →
    (∫ x : E, x ∂α)=0 → (∫ x : E, x ∂β)=0 →
    crossEnergy (pairPowerMoment α p) (pairPowerMoment β p) (pairPowerCross α β p) ≤ 0 ∧
    0 ≤ crossEnergy (pairPowerMoment α (2*p)) (pairPowerMoment β (2*p))
      (pairPowerCross α β (2*p))

/-- Genuine variance inequality for the actual closed centered star-shaped
body in the unit ball, relative to its volume-matched ball. The sole
analytic premise consists of the two stated signed energy signs above. -/
theorem closedStarBody_power_variance_of_energy_signs
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0:E) 1) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume:Measure E) K ≠ 0)
    (hcenter : (∫ x : E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) (hEnergy : BoundedCenteredPowerEnergySigns E p) :
    let k := ((powerUnitBallProb : Measure E) K).toReal^(2/(Module.finrank ℝ E:ℝ))
    let γ := ConvexDistancePolar.normalizedVolume (closedBall (0:E) (√k))
    (volume : Measure E) (closedBall (0:E) (√k)) = (volume : Measure E) K ∧
      ((∫ x : E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
      (∫ x : E, ‖x‖^2 ∂γ))^p * pairPowerVariance γ p ≤
      pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p := by
  dsimp only
  let α := ConvexDistancePolar.normalizedVolume K
  let η : Measure E := powerUnitBallProb
  obtain ⟨m,hm,hm1,hα,hQ,hαb,hβb,hCross,hCross2⟩ :=
    closedStarBody_power_cross_moment_comparison K hK h0 hstar hsub hd hvol hp1 hp2
  let β : Measure E := powerDilationBallProb (√m)
  let _ : IsProbabilityMeasure α := hα
  have hβcenter : (∫ x : E, x ∂β)=0 :=
    (ConvexDistancePolar.unitBallProb_dilation_data (E:=E) (√m) (Real.sqrt_pos.2 hm)).2.2.2.1
  obtain ⟨hSign,hSign2⟩ := hEnergy α β 1 (√m) zero_le_one (Real.sqrt_nonneg _) hαb hβb hcenter hβcenter
  have hηb : ∀ᵐ x ∂η, ‖x‖ ≤ 1 := powerUnitBallProb_norm_bound
  have hT : Measurable (fun x:E => √m • x) := by fun_prop
  have hdist (x y:E) : dist (√m•x) (√m•y)=√m*dist x y := by
    simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hUnit : m^p * pairPowerVariance η p ≤ pairPowerVariance α p :=
    pairPowerVariance_normalized_similarity α η p m (by linarith) hm.le _ hT hdist
      (boundedLaws_pairPower_integrable α α zero_le_one zero_le_one (by linarith) hαb hαb)
      (boundedLaws_pairPower_integrable α α zero_le_one zero_le_one (by linarith) hαb hαb)
      (boundedLaws_pairPower_integrable η η zero_le_one zero_le_one (by linarith) hηb hηb)
      (boundedLaws_pairPower_integrable η η zero_le_one zero_le_one (by linarith) hηb hηb)
      hCross hSign hCross2 hSign2
  exact equalVolume_power_variance_of_unit_comparison K hK.measurableSet hsub
    (show 0<Module.finrank ℝ E by omega) hvol (by linarith) hm.le hQ hUnit

#print axioms closedStarBody_power_variance_of_energy_signs
end PowerDistance
