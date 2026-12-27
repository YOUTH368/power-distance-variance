/- SPDX-License-Identifier: MIT -/
import ShiftedCovarianceGlobalDeficit
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact unit-radius form of the global quantitative covariance inequality.
The coefficient is strictly positive for every permitted shifted pair. -/
theorem actualShiftedUnitGlobalDeficit
    (K:Set E) (hK:IsClosed K) (h0:0∈K) (hs:StarConvex ℝ 0 K)
    (hbound:Bornology.IsBounded K) (hd:2≤Module.finrank ℝ E)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    (hc:(∫ x:E,x ∂normalizedVolume K)=0)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1) :
    let β : Measure E := unitBallProb
    let α := normalizedVolume K
    let F := shiftedBallObservable a s
    let H := shiftedBallObservable b t
    let QB := ∫ x:E,‖x‖^2 ∂β
    let G := (∫ x:E,‖x‖^2 ∂α)-QB
    0<QB ∧ 0<pairObservableCovariance β F H/QB ∧
    (pairObservableCovariance β F H/QB)*G ≤
      pairObservableCovariance α F H-pairObservableCovariance β F H := by
  have hv0 : (volume:Measure E) K≠0 := hv.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  obtain ⟨r,hr,hVr,hQ,hC,hineq⟩ := bounded_closedStarBody_shifted_covariance_global_deficit
    K hK h0 hs hbound hd hv0 hc ha hb
    (show 1≤2*s by linarith) (show 2*s≤2 by linarith)
    (show 1≤2*t by linarith) (show 2*t≤2 by linarith)
  let d:=Module.finrank ℝ E
  let W:ℝ := (volume:Measure E).real (closedBall (0:E) 1)
  have hW : 0<W := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hrReal := congrArg ENNReal.toReal (hVr.trans hv)
  change (volume:Measure E).real (closedBall (0:E) r)=W at hrReal
  rw [Measure.addHaar_real_closedBall' volume (0:E) hr.le] at hrReal
  change r^d*W=W at hrReal
  have hrP : r^d=1 := by
    apply (mul_left_inj' hW.ne').mp
    simpa only [one_mul] using hrReal
  have hr1 : r=1 := (pow_left_inj₀ hr.le zero_le_one (show d≠0 by dsimp [d]; omega)).mp (by simpa using hrP)
  subst r
  simp only [show 2*s/2=s by ring, show 2*t/2=t by ring] at hC hineq
  dsimp only
  change 0<(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)) at hQ
  change 0<pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t) at hC
  refine ⟨hQ, div_pos hC hQ, ?_⟩
  let C := pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t)
  let Q := ∫ x:E, ‖x‖^2 ∂(unitBallProb:Measure E)
  let A := ∫ x:E, ‖x‖^2 ∂normalizedVolume K
  change C*(A/Q-1) ≤ _ at hineq
  change (C/Q)*(A-Q) ≤ _
  have he : (C/Q)*(A-Q)=C*(A/Q-1) := by
    have hQ0 : Q≠0 := hQ.ne'
    field_simp [hQ0]
  rw [he]
  exact hineq
#print axioms actualShiftedUnitGlobalDeficit
end
end PowerDistance
