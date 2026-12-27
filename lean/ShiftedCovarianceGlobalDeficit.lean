/- SPDX-License-Identifier: MIT -/
import ActualBallCovarianceLowerGrowth
import ShiftedCovarianceStarMinimum
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual global covariance deficit controlled from below by the excess
normalized second moment, with a strictly positive coefficient. -/
theorem bounded_closedStarBody_shifted_covariance_global_deficit
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b) (hp1 : 1≤p) (hp2 : p≤2) (hq1 : 1≤q) (hq2 : q≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume : Measure E) (closedBall (0:E) r)=(volume : Measure E) K ∧
      let B := closedBall (0:E) r
      let α := ConvexDistancePolar.normalizedVolume K
      let γ := ConvexDistancePolar.normalizedVolume B
      let F := shiftedBallObservable a (p/2)
      let G := shiftedBallObservable b (q/2)
      let QK := ∫ x:E, ‖x‖^2 ∂α
      let QB := ∫ x:E, ‖x‖^2 ∂γ
      0 < QB ∧ 0 < pairObservableCovariance γ F G ∧
      pairObservableCovariance γ F G * (QK/QB-1) ≤
        pairObservableCovariance α F G - pairObservableCovariance γ F G := by
  obtain ⟨r,hr,hv,_⟩ := bounded_closedStarBody_power_variance K hK h0 hstar hbounded hd hvol hcenter hp1 hp2
  let B := closedBall (0:E) r
  let α := ConvexDistancePolar.normalizedVolume K
  let γ := ConvexDistancePolar.normalizedVolume B
  let F := shiftedBallObservable a (p/2)
  let G := shiftedBallObservable b (q/2)
  obtain ⟨ν,hν,hα,hLaw,hs,hsI,hm,hQ⟩ := bounded_closedStarBody_radius_law K hK h0 hstar hbounded hd hvol
  let _ : IsProbabilityMeasure ν := hν
  let _ : IsProbabilityMeasure α := hα
  let m := ∫ s,s ∂ν
  let β : Measure E := powerDilationBallProb (√m)
  obtain ⟨R,hKR⟩ := hbounded.subset_closedBall (0:E)
  have hR : 0≤R := le_trans (norm_nonneg (0:E)) (by simpa only [mem_closedBall,dist_zero_right] using hKR h0)
  have hαb : ∀ᵐ x ∂α, ‖x‖ ≤ R := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hKR hx
  have hcmp : pairObservableCovariance β F G ≤ pairObservableCovariance α F G :=
    shiftedCovariance_momentMatched hd α ν hLaw hs hsI hm hR hαb hcenter ha hb hp1 hp2 hq1 hq2
  obtain ⟨hQB,hMoment,hEqMoment⟩ := power_inertia_equalVolume K hK.measurableSet hbounded hr hd hv
  let I := ∫ x:E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)
  have hI : 0 < I := powerUnitBall_second_moment_pos (by omega)
  have hγ : γ = (powerDilationBallProb r : Measure E) := (ConvexDistancePolar.map_smul_unitBallProb r hr).symm
  have hQγ : (∫ x:E, ‖x‖^2 ∂γ)=r^2*I := by rw [hγ,powerDilationBall_second_moment r hr.le]
  change (∫ x:E, ‖x‖^2 ∂γ) ≤ ∫ x:E, ‖x‖^2 ∂α at hMoment
  change (∫ x:E, ‖x‖^2 ∂α)=m*I at hQ
  rw [hQγ,hQ] at hMoment
  have hrm : r^2≤ m := (mul_le_mul_iff_right₀ hI).1 (by simpa only [mul_comm] using hMoment)
  have hgrowth := shiftedCovariance_ball_linear_growth (E:=E)
    (show 0<Module.finrank ℝ E by omega) ha hb (show 0<p/2 by linarith) (show 0<q/2 by linarith)
    (show p/2≤1 by linarith) (show q/2≤1 by linarith) (show 1≤p/2+q/2 by linarith)
    (sq_pos_of_pos hr) hrm
  change 0 < pairObservableCovariance (powerDilationBallProb (√(r^2)) : Measure E) F G ∧
    (m/r^2)*pairObservableCovariance (powerDilationBallProb (√(r^2)) : Measure E) F G ≤
      pairObservableCovariance β F G at hgrowth
  rw [Real.sqrt_sq hr.le,←hγ] at hgrowth
  have hQBpos : 0 < ∫ x:E, ‖x‖^2 ∂γ := by rw [hQγ]; positivity
  have hratio : (∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ) = m/r^2 := by
    rw [hQ,hQγ]
    field_simp [hI.ne',hr.ne']
  refine ⟨r,hr,hv,hQBpos,hgrowth.1,?_⟩
  change pairObservableCovariance γ F G *
      ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ)-1) ≤
    pairObservableCovariance α F G-pairObservableCovariance γ F G
  rw [hratio]
  have hg := hgrowth.2.trans hcmp
  linarith only [hg,show pairObservableCovariance γ F G*(m/r^2-1)=
    (m/r^2)*pairObservableCovariance γ F G-pairObservableCovariance γ F G by ring]

#print axioms bounded_closedStarBody_shifted_covariance_global_deficit
end
end PowerDistance
