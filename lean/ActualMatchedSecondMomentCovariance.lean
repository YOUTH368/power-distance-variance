/- SPDX-License-Identifier: MIT -/
import ShiftedCovarianceGlobalDeficit
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact comparison at the matched centered second moment: for a given
equal-volume positive-radius ball B, the intermediate ball Bm has radius
r*sqrt(QK/QB). Both inequalities and strict positivity are unconditional
in the bounded closed centroid-star class. -/
theorem bounded_closedStarBody_shifted_covariance_matched_secondMoment
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {r : ℝ} (hr : 0<r)
    (hv : (volume : Measure E) (closedBall (0:E) r)=(volume : Measure E) K)
    {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b) (hp1 : 1≤p) (hp2 : p≤2) (hq1 : 1≤q) (hq2 : q≤2) :
      let B := closedBall (0:E) r
      let α := ConvexDistancePolar.normalizedVolume K
      let γ := ConvexDistancePolar.normalizedVolume B
      let F := shiftedBallObservable a (p/2)
      let G := shiftedBallObservable b (q/2)
      let QK := ∫ x:E, ‖x‖^2 ∂α
      let QB := ∫ x:E, ‖x‖^2 ∂γ
      let m := QK/QB
      let Bm := closedBall (0:E) (r*Real.sqrt m)
      let γm := ConvexDistancePolar.normalizedVolume Bm
      0 < QB ∧ 1 ≤ m ∧ 0 < m*pairObservableCovariance γ F G ∧
      m*pairObservableCovariance γ F G ≤ pairObservableCovariance γm F G ∧
      pairObservableCovariance γm F G ≤ pairObservableCovariance α F G := by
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
  have hratio_one : 1≤(∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ) := by
    rw [hratio]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa using hrm)
  have hmpos : 0 < m := (sq_pos_of_pos hr).trans_le hrm
  have hmul : r^2*(m/r^2)=m := by field_simp [hr.ne']
  have hRmatch : r*Real.sqrt ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ)) = Real.sqrt m := by
    rw [hratio]
    calc
      r*Real.sqrt (m/r^2) = Real.sqrt (r^2)*Real.sqrt (m/r^2) := by rw [Real.sqrt_sq hr.le]
      _ = Real.sqrt (r^2*(m/r^2)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt m := by rw [hmul]
  have hβ : ConvexDistancePolar.normalizedVolume
      (closedBall (0:E) (r*Real.sqrt ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ)))) = β := by
    rw [hRmatch]
    exact (ConvexDistancePolar.map_smul_unitBallProb _ (Real.sqrt_pos_of_pos hmpos)).symm
  refine ⟨hQBpos,hratio_one,?_ ,?_,?_⟩
  · exact mul_pos (zero_lt_one.trans_le hratio_one) hgrowth.1
  · change ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ))*pairObservableCovariance γ F G ≤
      pairObservableCovariance (ConvexDistancePolar.normalizedVolume
        (closedBall (0:E) (r*Real.sqrt ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ))))) F G
    rw [hβ,hratio]
    exact hgrowth.2
  · change pairObservableCovariance (ConvexDistancePolar.normalizedVolume
        (closedBall (0:E) (r*Real.sqrt ((∫ x:E, ‖x‖^2 ∂α)/(∫ x:E, ‖x‖^2 ∂γ))))) F G ≤
        pairObservableCovariance α F G
    rw [hβ]
    exact hcmp

#print axioms bounded_closedStarBody_shifted_covariance_matched_secondMoment
end
end PowerDistance
