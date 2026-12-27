/- SPDX-License-Identifier: MIT -/
import ActualShiftedLocalLower
import ActualUnitBallRelativeVolume
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For actual centroid-star bodies the local covariance deficit has the
relative-volume lower coefficient 4k/d up to arbitrary positive error,
provided the boundary coefficient k is positive. -/
theorem actualShiftedRelativeVolumeLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    (hk:0<shiftedMixedLocalFactor e a b s t)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h))
      (_hc:(∫ x:E,x ∂normalizedVolume K)=0),
      (4*shiftedMixedLocalFactor e a b s t/(Module.finrank ℝ E:ℝ)-ε)*
        ((volume:Measure E).real (K\closedBall (0:E) 1)/
          (volume:Measure E).real (closedBall (0:E) 1))^2 ≤
      pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t) := by
  let k := shiftedMixedLocalFactor e a b s t
  let d:ℝ := Module.finrank ℝ E
  have hdpos : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  let η := min (min (k/2) (1/d)) (ε/(1+4*k+4/d))
  have hden : 0<1+4*k+4/d := by dsimp [k]; positivity
  have hη : 0<η := lt_min (lt_min (by dsimp [k]; positivity) (by positivity)) (div_pos hε hden)
  have hηk : η≤k/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η≤1/d := (min_le_left _ _).trans (min_le_right _ _)
  have hηe : η*(1+4*k+4/d)≤ε := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hcoef : 4*k/d-ε≤(k-η)*(4/d-4*η) := by
    rw [show 4*k/d=k*(4/d) by ring]
    nlinarith only [hηe,hη,sq_nonneg η]
  obtain ⟨hM,hhM,hMoment⟩ := actualUnitBallRelativeVolumeMoment_shell_lower (E:=E)
    (show 0<Module.finrank ℝ E by omega) hη hηd
  obtain ⟨hC,hhC,hCov⟩ := actualShiftedLocalCovariance_lower e he hd ha hb hs0 hs1 ht0 ht1 hη
  let h:=min hM hC
  refine ⟨h,lt_min hhM hhC,?_⟩
  intro K hK h0 hstar hv hIn hOut hc
  have hm : h≤hM := min_le_left _ _
  have hn : h≤hC := min_le_right _ _
  have hL := hMoment K hK h0 hstar hv
    ((closedBall_subset_closedBall (by linarith only [hm])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hm])))
  have hC' := hCov K hK hv
    ((closedBall_subset_closedBall (by linarith only [hn])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hn]))) hc
  have hkη : 0≤k-η := by change 0<k at hk; linarith only [hηk,hk]
  have hMul := mul_le_mul_of_nonneg_left hL hkη
  rw [←mul_assoc] at hMul
  exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hMul.trans hC')
#print axioms actualShiftedRelativeVolumeLower
end
end PowerDistance
