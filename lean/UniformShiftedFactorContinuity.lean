/- SPDX-License-Identifier: MIT -/
import UniformShiftedPairContinuity
set_option warningAsError true
set_option maxHeartbeats 800000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {a b p q : P→ℝ}

theorem shiftedMixedLocalFactor_continuousOn_param (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1) :
    ContinuousOn (fun x => shiftedMixedLocalFactor e (a x) (b x) (p x) (q x)) S := by
  let β:Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ y:E ∂β, ‖y‖≤2 :=
    (normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl).mono
      (fun _ hy => hy.trans (by norm_num))
  have hD := bounded_cross_distance_ae_four β β hβ hβ
  have hM := shiftedPairCross_continuousOn_param β β hD ha hp hA hP
  have hN := shiftedPairCross_continuousOn_param β β hD hb hq hB hQ
  have hF := shiftedUnitBoundaryFactor_continuousOn_param e he hd hL ha hp hA hP
  have hG := shiftedUnitBoundaryFactor_continuousOn_param e he hd hL hb hq hB hQ
  have hH := mixedUnitBoundaryFactor_continuousOn_param e he hd hL ha hb hp hq hA hB hP hQ
  exact (hH.sub (hN.mul hF)).sub (hM.mul hG)

theorem shiftedMixedEnergyCorrection_continuousOn_param (α:Measure E) [IsProbabilityMeasure α]
    (hα:∀ᵐ y:E ∂α, ‖y‖≤2)
    {L:ℝ} (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1) :
    ContinuousOn (fun x => shiftedMixedEnergyCorrection α (a x) (b x) (p x) (q x)) S := by
  let β:Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ y:E ∂β, ‖y‖≤2 :=
    (normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl).mono
      (fun _ hy => hy.trans (by norm_num))
  have hDaa := bounded_cross_distance_ae_four α α hα hα
  have hDbb := bounded_cross_distance_ae_four β β hβ hβ
  have hDab := bounded_cross_distance_ae_four α β hα hβ
  have hM := shiftedPairCross_continuousOn_param β β hDbb ha hp hA hP
  have hN := shiftedPairCross_continuousOn_param β β hDbb hb hq hB hQ
  have hF := ((shiftedPairCross_continuousOn_param α α hDaa ha hp hA hP).add hM).sub
    ((continuousOn_const (c:=(2:ℝ))).mul (shiftedPairCross_continuousOn_param α β hDab ha hp hA hP))
  have hG := ((shiftedPairCross_continuousOn_param α α hDaa hb hq hB hQ).add hN).sub
    ((continuousOn_const (c:=(2:ℝ))).mul (shiftedPairCross_continuousOn_param α β hDab hb hq hB hQ))
  have hH := ((mixedPairCross_continuousOn_param α α hDaa ha hb hp hq hA hB hP hQ).add
    (mixedPairCross_continuousOn_param β β hDbb ha hb hp hq hA hB hP hQ)).sub
    ((continuousOn_const (c:=(2:ℝ))).mul (mixedPairCross_continuousOn_param α β hDab ha hb hp hq hA hB hP hQ))
  exact (hH.sub (hN.mul hF)).sub (hM.mul hG)

#print axioms shiftedMixedLocalFactor_continuousOn_param
#print axioms shiftedMixedEnergyCorrection_continuousOn_param
end
end PowerDistance
