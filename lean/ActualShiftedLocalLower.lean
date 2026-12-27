/- SPDX-License-Identifier: MIT -/
import ActualShiftedLocalExpansion
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shiftedMixedEnergyCorrection_nonneg
    (hd : 2 ≤ Module.finrank ℝ E)
    (α : Measure E) [IsProbabilityMeasure α]
    {R a b s t : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hα : ∀ᵐ x : E ∂α, ‖x‖ ≤ R)
    (hc : (∫ x : E, x ∂α) = 0) :
    0 ≤ shiftedMixedEnergyCorrection α a b s t := by
  let β : Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ x : E ∂β, ‖x‖ ≤ 1 :=
    normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl
  have h := boundedCentered_shiftedPair_energySigns hd α β hR zero_le_one ha hb
    (show 1 ≤ 2*s by linarith) (show 2*s ≤ 2 by linarith)
    (show 1 ≤ 2*t by linarith) (show 2*t ≤ 2 by linarith)
    hα hβ hc unitBallProb_centroid_zero
  simp only [show 2*s/2=s by ring, show 2*t/2=t by ring] at h
  unfold shiftedMixedEnergyCorrection
  apply covarianceEnergyCorrection_nonneg
  · apply pairObservableMoment_nonneg
    intro r _
    exact sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith [sq_nonneg r]) (by linarith))
  · apply pairObservableMoment_nonneg
    intro r _
    exact sub_nonneg.mpr (Real.rpow_le_rpow hb (by linarith [sq_nonneg r]) (by linarith))
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Actual covariance deficit dominates the local sharp coefficient times
the second-moment gap, up to an arbitrarily small multiplicative loss. -/
theorem actualShiftedLocalCovariance_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h))
      (_hc:(∫ x:E,x ∂normalizedVolume K)=0),
    let α:=normalizedVolume K
    let β:Measure E:=unitBallProb
    let F:=shiftedBallObservable a s
    let H:=shiftedBallObservable b t
    let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    (shiftedMixedLocalFactor e a b s t-ε)*G ≤
      pairObservableCovariance α F H-pairObservableCovariance β F H := by
  obtain ⟨h,hh,hExp⟩ := actualShiftedLocalCovariance_expansion e he hd ha hb hs0 hs1 ht0 ht1 hε
  refine ⟨h,hh,?_⟩
  intro K hK hv hIn hOut hc
  let α:=normalizedVolume K
  have hKbound : Bornology.IsBounded K := isBounded_closedBall.subset hOut
  have hKfin : (volume:Measure E) K≠⊤ := hKbound.measure_lt_top.ne
  have hKpos : (volume:Measure E) K≠0 :=
    hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKpos hKfin
  have hα : ∀ᵐ x:E ∂α, ‖x‖≤1+h :=
    normalizedVolume_norm_bound_of_subset K hK.measurableSet hOut
  have hE := shiftedMixedEnergyCorrection_nonneg hd α (by linarith) ha hb hs0 hs1 ht0 ht1 hα hc
  exact sharpTransfer_lower hE (hExp K hK hv hIn hOut)
#print axioms shiftedMixedEnergyCorrection_nonneg
#print axioms actualShiftedLocalCovariance_lower
end
end PowerDistance
