/- SPDX-License-Identifier: MIT -/
import ShiftedCovarianceGlobalDeficit
import ShiftedMixtureMinimum
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Real
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Global actual variance deficit estimate for any nonzero finite positive
parameter measure on the compact shifted-power family. -/
theorem bounded_closedStarBody_shifted_mixture_global_deficit
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hbounded : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {L : ℝ} (hL : 0≤L) (lam : Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam : lam≠0) :
    ∃ r : ℝ, 0<r ∧ (volume : Measure E) (closedBall (0:E) r) = volume K ∧
      let B := closedBall (0:E) r
      let α := ConvexDistancePolar.normalizedVolume K
      let γ := ConvexDistancePolar.normalizedVolume B
      let F := shiftMixture lam
      let QK := ∫ x:E, ‖x‖^2 ∂α
      let QB := ∫ x:E, ‖x‖^2 ∂γ
      0 < QB ∧ 0 < pairObservableCovariance γ F F ∧
      pairObservableCovariance γ F F * (QK/QB-1) ≤
        pairObservableCovariance α F F - pairObservableCovariance γ F F := by
  obtain ⟨r,hr,hv,_⟩ := bounded_closedStarBody_power_variance K hK h0 hstar hbounded hd hvol hcenter
    (show (1:ℝ)≤1 by norm_num) (show (1:ℝ)≤2 by norm_num)
  let B := closedBall (0:E) r
  let μ := ConvexDistancePolar.normalizedVolume K
  let ν := ConvexDistancePolar.normalizedVolume B
  let _ : IsProbabilityMeasure μ := ConvexDistancePolar.normalizedVolume_probability K hvol hbounded.measure_lt_top.ne
  let _ : IsProbabilityMeasure ν := ConvexDistancePolar.normalizedVolume_probability B (by rw [hv]; exact hvol)
    measure_closedBall_lt_top.ne
  obtain ⟨R,hR⟩ := hbounded.subset_closedBall (0:E)
  have hR0 : 0≤R := le_trans (norm_nonneg (0:E)) (by simpa only [mem_closedBall,dist_zero_right] using hR h0)
  have hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem K hK.measurableSet] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hR hx
  have hν : ∀ᵐ x ∂ν, ‖x‖ ≤ r := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem B isClosed_closedBall.measurableSet] with x hx
    simpa only [B,mem_closedBall,dist_zero_right] using hx
  let A := fun t : ShiftParams L × ShiftParams L => pairObservableCovariance μ (shiftFamily t.1) (shiftFamily t.2)
  let C := fun t : ShiftParams L × ShiftParams L => pairObservableCovariance ν (shiftFamily t.1) (shiftFamily t.2)
  have hA : Integrable A (lam.prod lam) :=
    shiftedMixture_covariance_integrable hL (by positivity : 0≤R+R) μ lam (bounded_pair_distance_ae μ hμ)
  have hC : Integrable C (lam.prod lam) :=
    shiftedMixture_covariance_integrable hL (by positivity : 0≤r+r) ν lam (bounded_pair_distance_ae ν hν)
  have hAeq := shiftedMixture_variance_identity hL (by positivity : 0≤R+R) μ lam (bounded_pair_distance_ae μ hμ)
  have hCeq := shiftedMixture_variance_identity hL (by positivity : 0≤r+r) ν lam (bounded_pair_distance_ae ν hν)
  let QK : ℝ := ∫ x:E, ‖x‖^2 ∂μ
  let QB : ℝ := ∫ x:E, ‖x‖^2 ∂ν
  have hpair (t : ShiftParams L × ShiftParams L) : 0 < QB ∧ 0 < C t ∧
      C t*(QK/QB-1) ≤ A t-C t := by
    obtain ⟨s,hs,hsv,hqb,hcv,hle⟩ := bounded_closedStarBody_shifted_covariance_global_deficit K hK h0 hstar hbounded hd hvol hcenter
      t.1.property.1 t.2.property.1 t.1.property.2.2.1 t.1.property.2.2.2 t.2.property.2.2.1 t.2.property.2.2.2
    have hes := matchedRadius_unique (E:=E) (by omega) hs hr (hsv.trans hv.symm)
    subst s
    exact ⟨hqb,hcv,hle⟩
  have t0 : ShiftParams L := ⟨(0,1),by exact ⟨le_rfl,hL,le_rfl,by norm_num⟩⟩
  have hQB := (hpair (t0,t0)).1
  have hsup : Function.support C = Set.univ := by
    ext t
    simp [Function.mem_support,(hpair t).2.1.ne']
  have hnonzero : (lam.prod lam) Set.univ ≠ 0 := by
    rw [←Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr hlam) (Measure.measure_univ_ne_zero.mpr hlam)
  have hcpos : 0 < ∫ t,C t ∂(lam.prod lam) := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (hpair t).2.1.le) hC,hsup]
    exact bot_lt_iff_ne_bot.mpr hnonzero
  have hcomp : (∫ t, C t*(QK/QB-1) ∂(lam.prod lam)) ≤ ∫ t,A t-C t ∂(lam.prod lam) :=
    integral_mono (hC.mul_const _) (hA.sub hC) (fun t => (hpair t).2.2)
  rw [integral_mul_const,integral_sub hA hC] at hcomp
  refine ⟨r,hr,hv,hQB,?_,?_⟩
  · change 0 < pairObservableCovariance ν (shiftMixture lam) (shiftMixture lam)
    rw [hCeq]
    exact hcpos
  · change pairObservableCovariance ν (shiftMixture lam) (shiftMixture lam)*(QK/QB-1) ≤
      pairObservableCovariance μ (shiftMixture lam) (shiftMixture lam)-
        pairObservableCovariance ν (shiftMixture lam) (shiftMixture lam)
    rw [hAeq,hCeq]
    exact hcomp

#print axioms bounded_closedStarBody_shifted_mixture_global_deficit
end
end PowerDistance
