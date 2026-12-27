/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureFactorPositive
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set ConvexDistancePolar SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftedMixtureVarianceDeficit (K:Set E) {L:ℝ} (lam:Measure (ShiftParams L)) : ℝ :=
    pairObservableCovariance (normalizedVolume K) (shiftMixture lam) (shiftMixture lam)-
    pairObservableCovariance (unitBallProb:Measure E) (shiftMixture lam) (shiftMixture lam)

/-- Actual finite positive mixture local lower, by the uniform expansion
and the nonnegative centered integrated energy correction. -/
theorem actualShiftedMixtureLocalLower (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0,∀ K:Set E,IsClosed K →
      (volume:Measure E) K=volume (closedBall (0:E) 1) →
      closedBall (0:E) (1-h)⊆K → K⊆closedBall (0:E) (1+h) →
      (∫ x:E,x ∂normalizedVolume K)=0 →
      (shiftedMixtureLocalFactor e lam-ε)*geometryQuadraticRadialDefect K≤
        shiftedMixtureVarianceDeficit K lam := by
  obtain ⟨h₀,hh₀,hExp⟩ := actualShiftedMixtureLocalExpansion e he hd hL lam hε
  let h:=min h₀ 1
  refine ⟨h,lt_min hh₀ zero_lt_one,?_⟩
  intro K hK hv hIn hOut hc
  have hle : h≤h₀ := min_le_left _ _
  have hle1 : h≤1 := min_le_right _ _
  have hSub : K⊆closedBall (0:E) 2 := hOut.trans (closedBall_subset_closedBall (by linarith))
  have hBound : Bornology.IsBounded K := isBounded_closedBall.subset hSub
  have hK0 : (volume:Measure E) K≠0 := hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hKfin : (volume:Measure E) K≠⊤ := hBound.measure_lt_top.ne
  let α := normalizedVolume K
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hK0 hKfin
  have hα : ∀ᵐ x:E ∂α,‖x‖≤2 :=
    normalizedVolume_norm_bound_of_subset K hK.measurableSet hSub
  have hE := shiftedMixtureEnergyCorrection_nonneg hd α hα hc lam
  exact sharpTransfer_lower hE (hExp K hK hv
    ((closedBall_subset_closedBall (by linarith)).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith))))

#print axioms actualShiftedMixtureLocalLower
end
end PowerDistance
