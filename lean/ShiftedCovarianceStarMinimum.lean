/- SPDX-License-Identifier: MIT -/
import ShiftedCovarianceMomentMatched
import BoundedStarRadiusLaw
import PowerClosedConvexEquality
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bounded closed centroid-star set minimizes the actual covariance
of two arbitrary shifted powers only when it is almost everywhere the
matched-volume ball. Both shifts may vanish and exponents include endpoints. -/
theorem bounded_closedStarBody_shifted_covariance_minimum_iff
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b) (hp1 : 1≤p) (hp2 : p≤2) (hq1 : 1≤q) (hq2 : q≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume : Measure E) (closedBall (0:E) r)=(volume : Measure E) K ∧
      let B := closedBall (0:E) r
      let F := shiftedBallObservable a (p/2)
      let G := shiftedBallObservable b (q/2)
      pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) F G ≤
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) F G ∧
      (pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) F G =
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) F G ↔
        K =ᵐ[(volume : Measure E)] B) := by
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
  have hγb : pairObservableCovariance γ F G ≤ pairObservableCovariance β F G := by
    rcases lt_or_eq_of_le hrm with hlt | heq
    · rw [hγ,←Real.sqrt_sq hr.le]
      exact (shiftedCovariance_ball_strict (show 0<Module.finrank ℝ E by omega) ha hb
        (by linarith : 0<p/2) (by linarith : 0<q/2) (sq_pos_of_pos hr) hlt).le
    · have hh : √m=r := by rw [←heq,Real.sqrt_sq hr.le]
      rw [hγ,show β = powerDilationBallProb r by unfold β; rw [hh]]
  refine ⟨r,hr,hv,hγb.trans hcmp,?_⟩
  constructor
  · intro hEq
    have hrmEq : r^2=m := by
      by_contra hn
      have hlt : r^2< m := lt_of_le_of_ne hrm hn
      have hstrict := shiftedCovariance_ball_strict (E:=E) (show 0<Module.finrank ℝ E by omega) ha hb
        (by linarith : 0<p/2) (by linarith : 0<q/2) (sq_pos_of_pos hr) hlt
      rw [Real.sqrt_sq hr.le,←hγ] at hstrict
      exact (ne_of_lt (hstrict.trans_le hcmp)) hEq.symm
    apply hEqMoment.mp
    change (∫ x:E, ‖x‖^2 ∂α)=(∫ x:E, ‖x‖^2 ∂γ)
    rw [hQ,hQγ,hrmEq]
  · intro hAE
    have he : α=γ := by
      unfold α γ ConvexDistancePolar.normalizedVolume
      rw [hv,Measure.restrict_congr_set hAE]
    change pairObservableCovariance α F G = pairObservableCovariance γ F G
    rw [he]

/-- For bounded closed centered convex bodies, equality is literal set
identity with the volume-matched ball, not just a.e. equality. -/
theorem bounded_closedConvex_shifted_covariance_minimum_iff
    (K : Set E) (hK : IsClosed K) (hconv : Convex ℝ K) (hbounded : Bornology.IsBounded K)
    (hd : 2≤Module.finrank ℝ E) (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {a b p q : ℝ} (ha : 0≤a) (hb : 0≤b) (hp1 : 1≤p) (hp2 : p≤2) (hq1 : 1≤q) (hq2 : q≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume : Measure E) (closedBall (0:E) r)=(volume : Measure E) K ∧
      let B := closedBall (0:E) r
      let F := shiftedBallObservable a (p/2)
      let G := shiftedBallObservable b (q/2)
      pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) F G ≤
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) F G ∧
      (pairObservableCovariance (ConvexDistancePolar.normalizedVolume K) F G =
        pairObservableCovariance (ConvexDistancePolar.normalizedVolume B) F G ↔ K=B) := by
  have hfin : (volume:Measure E) K ≠ ∞ := hbounded.measure_lt_top.ne
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume K) :=
    ConvexDistancePolar.normalizedVolume_probability K hvol hfin
  have hmem : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K) ∈ K :=
    hconv.integral_mem hK (ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet)
      (ConvexDistancePolar.normalizedVolume_integrable_id K hK.measurableSet hbounded)
  rw [hcenter] at hmem
  obtain ⟨r,hr,hv,hle,hiff⟩ := bounded_closedStarBody_shifted_covariance_minimum_iff K hK hmem
    (hconv.starConvex hmem) hbounded hd hvol hcenter ha hb hp1 hp2 hq1 hq2
  refine ⟨r,hr,hv,hle,?_⟩
  constructor
  · intro h
    exact closedConvex_eq_ball_of_ae K hK hconv hr (hiff.mp h)
  · intro h
    exact congrArg (fun S : Set E => pairObservableCovariance (ConvexDistancePolar.normalizedVolume S)
      (shiftedBallObservable a (p/2)) (shiftedBallObservable b (q/2))) h

#print axioms bounded_closedStarBody_shifted_covariance_minimum_iff
#print axioms bounded_closedConvex_shifted_covariance_minimum_iff
end PowerDistance
