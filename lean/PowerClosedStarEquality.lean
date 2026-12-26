/- SPDX-License-Identifier: MIT -/
import PowerDistanceClosedStarFinal
import PowerBallVariancePositive
import ConvexVarianceStability
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The lower bound on the second moment about the origin, and its exact
equality characterization for bounded measurable equal-volume competitors. -/
theorem power_inertia_equalVolume (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    {r : ℝ} (hr : 0<r) (hd : 2≤Module.finrank ℝ E)
    (hv : (volume:Measure E) (closedBall (0:E) r)=(volume:Measure E) K) :
    let B := closedBall (0:E) r
    let QK := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K
    let QB := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B
    0 < QB ∧ QB ≤ QK ∧ (QK = QB ↔ K =ᵐ[(volume:Measure E)] B) := by
  dsimp only
  let B := closedBall (0:E) r
  let QK := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K
  let QB := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B
  let δ := (volume:Measure E).real (B \ K) / (volume:Measure E).real B
  have hdim : 0 < Module.finrank ℝ E := by omega
  have hdreal : 0 < (Module.finrank ℝ E:ℝ) := by exact_mod_cast hdim
  have hvpos : 0 < (volume:Measure E).real B :=
    ENNReal.toReal_pos (measure_closedBall_pos (volume:Measure E) (0:E) hr).ne' measure_closedBall_lt_top.ne
  have hQBformula : QB = (Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2) * r^2 := by
    simpa only [QB,B,dist_zero_right,ConvexDistancePolar.haarUniform,ConvexDistancePolar.normalizedVolume] using
      ConvexDistancePolar.haarUniform_closedBall_dist_sq (0:E) r hr hdim
  have hQB : 0<QB := by rw [hQBformula]; positivity
  have hGap : r^2*(2/(Module.finrank ℝ E:ℝ))*δ^2 ≤ QK-QB := by
    simpa only [δ,QK,QB,B,dist_zero_right,ConvexDistancePolar.haarUniform,ConvexDistancePolar.normalizedVolume] using
      ConvexDistancePolar.haarUniform_dist_secondMoment_deficit_ge_twoShell_quadratic K hK hb (0:E) r hr hd hv
  have hcoef : 0<r^2*(2/(Module.finrank ℝ E:ℝ)) := by positivity
  have hle : QB ≤ QK := by linarith only [hGap,mul_nonneg hcoef.le (sq_nonneg δ)]
  refine ⟨hQB,hle,?_⟩
  constructor
  · intro heq
    have hδ : δ=0 := by
      by_contra hne
      have hpos := mul_pos hcoef (sq_pos_of_ne_zero hne)
      linarith only [hGap,heq,hpos]
    have hzero : (volume:Measure E).real (B \ K) = 0 := by
      have := (div_eq_zero_iff.mp hδ).resolve_right hvpos.ne'
      exact this
    have hfin : (volume:Measure E) (B \ K) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top).ne
    have hBzero : (volume:Measure E) (B \ K)=0 := by
      by_contra hne
      exact (ne_of_gt (ENNReal.toReal_pos hne hfin)) hzero
    have hswap : (volume:Measure E) (B \ K) = (volume:Measure E) (K \ B) :=
      measure_sdiff_symm measurableSet_closedBall.nullMeasurableSet hK.nullMeasurableSet hv
        (lt_of_le_of_lt (measure_mono inter_subset_left) measure_closedBall_lt_top).ne
    change K =ᵐ[(volume:Measure E)] B
    rw [ae_eq_set,←hswap]
    exact ⟨hBzero,hBzero⟩
  · intro hAE
    have he : ConvexDistancePolar.normalizedVolume K = ConvexDistancePolar.normalizedVolume B := by
      unfold ConvexDistancePolar.normalizedVolume
      rw [hv,Measure.restrict_congr_set hAE]
    change _ = _
    rw [he]

/-- All bounded closed centroid-star bodies minimize actual pair-distance
power variance only when they agree a.e. with the volume-matched ball. -/
theorem bounded_closedStarBody_power_variance_minimum_iff
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hb : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume:Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) :
    ∃ r : ℝ, 0 < r ∧ (volume:Measure E) (closedBall (0:E) r)=(volume:Measure E) K ∧
      let B := closedBall (0:E) r
      pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p ≤
        pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p ∧
      (pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p =
        pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p ↔
        K =ᵐ[(volume:Measure E)] B) := by
  obtain ⟨r,hr,hv,hcmp⟩ :=
    bounded_closedStarBody_power_variance K hK h0 hstar hb hd hvol hcenter hp1 hp2
  let B := closedBall (0:E) r
  let QK := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K
  let QB := ∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B
  let VK := pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p
  let VB := pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p
  obtain ⟨hQB,hMoment,hEqMoment⟩ := power_inertia_equalVolume K hK.measurableSet hb hr hd hv
  have hVB : 0<VB := powerBall_variance_pos (show 0<Module.finrank ℝ E by omega) hr (by linarith)
  have hm : 1 ≤ QK/QB := (le_div_iff₀ hQB).2 (by simpa only [one_mul] using hMoment)
  have hpow : 1≤(QK/QB)^p := by
    have h := Real.rpow_le_rpow (show 0≤(1:ℝ) by norm_num) hm (show 0≤p by linarith)
    simpa only [Real.one_rpow] using h
  have hcmp' : (QK/QB)^p*VB ≤ VK := hcmp
  have hle : VB ≤ VK := (le_mul_of_one_le_left hVB.le hpow).trans hcmp'
  refine ⟨r,hr,hv,hle,?_⟩
  constructor
  · intro hEq
    have hm1 := normalized_variance_eq_forces_m_one hm (show 0<p by linarith) hVB hcmp' hEq
    have hQeq : QK=QB := by have hh := (div_eq_iff hQB.ne').mp hm1; simpa only [one_mul] using hh
    exact hEqMoment.mp hQeq
  · intro hAE
    have he : ConvexDistancePolar.normalizedVolume K = ConvexDistancePolar.normalizedVolume B := by
      unfold ConvexDistancePolar.normalizedVolume
      rw [hv,Measure.restrict_congr_set hAE]
    change VK = VB
    exact congrArg (fun μ : Measure E => pairPowerVariance μ p) he

#print axioms power_inertia_equalVolume
#print axioms bounded_closedStarBody_power_variance_minimum_iff
end PowerDistance
