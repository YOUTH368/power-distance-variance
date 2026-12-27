/- SPDX-License-Identifier: MIT -/
import ActualMatchedSecondMomentCovariance
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Set Metric MeasureTheory Real
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Zero-shift powered cross covariance scales by the sum of the two
exponents in squared radius. This is exact for actual normalized balls. -/
theorem purePairCovariance_normalizedBall_scaling {r m s t:ℝ}
    (hr:0 < r) (hm:0 < m) (hs:0 < s) (ht:0 < t) :
    let F := shiftedBallObservable 0 s
    let G := shiftedBallObservable 0 t
    pairObservableCovariance
      (ConvexDistancePolar.normalizedVolume (closedBall (0:E) (r*Real.sqrt m))) F G =
      m^(s+t)*pairObservableCovariance
        (ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)) F G := by
  dsimp only
  let F := shiftedBallObservable 0 s
  let G := shiftedBallObservable 0 t
  let η : Measure E := powerUnitBallProb
  let ν := η.prod η
  let A := ∫ z:E×E, F (dist z.1 z.2) ∂ν
  let B := ∫ z:E×E, G (dist z.1 z.2) ∂ν
  let C := ∫ z:E×E, F (dist z.1 z.2)*G (dist z.1 z.2) ∂ν
  have hcF : Continuous F := shiftedBallObservable_continuous 0 hs
  have hcG : Continuous G := shiftedBallObservable_continuous 0 ht
  have hcFG : Continuous (fun z=>F z*G z) := hcF.mul hcG
  have hF (k z:ℝ) : F (k*z)=(k^2)^s*F z := by
    dsimp [F,shiftedBallObservable]
    rw [zero_rpow hs.ne',zero_add,zero_add,sub_zero,sub_zero,mul_pow,
      Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  have hG (k z:ℝ) : G (k*z)=(k^2)^t*G z := by
    dsimp [G,shiftedBallObservable]
    rw [zero_rpow ht.ne',zero_add,zero_add,sub_zero,sub_zero,mul_pow,
      Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  have hScale (k:ℝ) (hk:0 < k) : pairObservableCovariance
      (ConvexDistancePolar.normalizedVolume (closedBall (0:E) k)) F G =
      (k^2)^(s+t)*momentCovariance A B C := by
    have hβ : (powerDilationBallProb k : Measure E)=
        ConvexDistancePolar.normalizedVolume (closedBall (0:E) k) :=
      ConvexDistancePolar.map_smul_unitBallProb k hk
    rw [←hβ]
    let β : Measure E := powerDilationBallProb k
    have hb : ∀ᵐ x ∂β, ‖x‖≤k := powerDilationBallProb_norm_bound hk.le
    have hcov := pairObservableCovariance_eq β F G
      (boundedLaws_pairObservable_integrable β β hb hb F hcF)
      (boundedLaws_pairObservable_integrable β β hb hb G hcG)
      (boundedLaws_pairObservable_integrable β β hb hb _ hcFG)
    change pairObservableCovariance β F G=_
    rw [hcov]
    change momentCovariance (pairObservableMoment (powerDilationBallProb k) F)
      (pairObservableMoment (powerDilationBallProb k) G)
      (pairObservableMoment (powerDilationBallProb k) (fun z=>F z*G z))=_
    rw [pairObservableMoment_ball_dilation k hk.le F hcF,
      pairObservableMoment_ball_dilation k hk.le G hcG,
      pairObservableMoment_ball_dilation k hk.le _ hcFG]
    simp only [hF,hG]
    have hEq : (fun z:E×E => ((k^2)^s*F (dist z.1 z.2))*((k^2)^t*G (dist z.1 z.2))) =
        fun z=>(k^2)^(s+t)*(F (dist z.1 z.2)*G (dist z.1 z.2)) := by
      funext z
      rw [Real.rpow_add (sq_pos_of_pos hk)]
      ring
    rw [hEq,integral_const_mul,integral_const_mul,integral_const_mul]
    change momentCovariance ((k^2)^s*A) ((k^2)^t*B) ((k^2)^(s+t)*C)=_
    rw [Real.rpow_add (sq_pos_of_pos hk)]
    unfold momentCovariance
    ring
  have hR := mul_pos hr (Real.sqrt_pos_of_pos hm)
  rw [hScale _ hR,hScale _ hr,mul_pow,Real.sq_sqrt hm.le,
    Real.mul_rpow (sq_nonneg _) hm.le]
  ring

#print axioms purePairCovariance_normalizedBall_scaling
end PowerDistance
