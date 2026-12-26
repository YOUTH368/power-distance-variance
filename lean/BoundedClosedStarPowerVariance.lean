/- SPDX-License-Identifier: MIT -/
import ClosedStarPowerVariance
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem boundedLaw_variance_map_dilation (μ : Measure E) [IsProbabilityMeasure μ]
    {R r p : ℝ} (hR : 0<R) (hr : 0≤r) (hp : 0≤p)
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ r) :
    pairPowerVariance (μ.map (fun x:E => R•x)) p =
      R^(2*p) * pairPowerVariance μ p := by
  let β := μ.map (fun x:E => R•x)
  have hT : Measurable (fun x:E => R•x) := by fun_prop
  let _ : IsProbabilityMeasure β := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R*r := by
    change ∀ᵐ x ∂(μ.map (fun x:E => R•x)), ‖x‖ ≤ R*r
    rw [ae_map_iff hT.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    filter_upwards [hb] with x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hx hR.le
  have h1 := boundedLaws_pairPower_integrable μ μ hr hr hp hb hb
  have h2 := boundedLaws_pairPower_integrable μ μ hr hr (show 0≤2*p by linarith) hb hb
  have h3 := boundedLaws_pairPower_integrable β β (mul_nonneg hR.le hr) (mul_nonneg hR.le hr) hp hβ hβ
  have h4 := boundedLaws_pairPower_integrable β β (mul_nonneg hR.le hr) (mul_nonneg hR.le hr) (show 0≤2*p by linarith) hβ hβ
  have hd (x y:E) : dist (R•x) (R•y)=R*dist x y := by
    simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have hsc1 : pairPowerMoment β p = R^p * pairPowerMoment μ p :=
    pairPowerMoment_map_similarity μ _ hT hR.le hp hd
  have hsc2 : pairPowerMoment β (2*p) = R^(2*p) * pairPowerMoment μ (2*p) :=
    pairPowerMoment_map_similarity μ _ hT hR.le (by linarith) hd
  change pairPowerVariance β p = _
  rw [pairPowerVariance_eq β p h3 h4,pairPowerVariance_eq μ p h1 h2,hsc1,hsc2]
  have hsq : (R^p)^2 = R^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hR.le]
    congr 1
    norm_num
    ring
  unfold momentVariance
  rw [mul_pow,hsq]
  ring

omit [FiniteDimensional ℝ E] in
theorem secondMoment_map_dilation (μ : Measure E) {R : ℝ} (hR : 0<R) :
    (∫ x:E, ‖x‖^2 ∂(μ.map (fun x:E => R•x))) =
      R^2 * ∫ x:E, ‖x‖^2 ∂μ := by
  have hF : Continuous (fun x:E => ‖x‖^2) := continuous_norm.pow 2
  rw [integral_map (by fun_prop : Measurable (fun x:E => R•x)).aemeasurable hF.aestronglyMeasurable]
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
  rw [integral_const_mul]

/-- Positive homothety removes the unit containment restriction. The analytic
interface is unchanged. The body is closed, bounded, and centroid-star. -/
theorem bounded_closedStarBody_power_variance_of_energy_signs
    (K : Set E) (hK : IsClosed K) (h0 : 0∈K) (hstar : StarConvex ℝ 0 K)
    (hb : Bornology.IsBounded K) (hd : 2≤Module.finrank ℝ E)
    (hvol : (volume:Measure E) K ≠ 0)
    (hcenter : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume K)=0)
    {p : ℝ} (hp1 : 1≤p) (hp2 : p≤2) (hEnergy : BoundedCenteredPowerEnergySigns E p) :
    ∃ r : ℝ, 0 < r ∧ (volume:Measure E) (closedBall (0:E) r)=(volume:Measure E) K ∧
      ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
      (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)))^p *
      pairPowerVariance (ConvexDistancePolar.normalizedVolume (closedBall (0:E) r)) p ≤
      pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p := by
  obtain ⟨R₀,hR₀⟩ := hb.subset_closedBall (0:E)
  let R := max R₀ 1
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : K ⊆ closedBall (0:E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let f : E → E := fun x => R•x
  let L := f ⁻¹' K
  have hf : Continuous f := continuous_const.smul continuous_id
  have hL : IsClosed L := hK.preimage hf
  have hL0 : 0 ∈ L := by simpa [L,f] using h0
  have hLstar : StarConvex ℝ 0 L := by
    apply StarConvex.preimage_smul
    simpa only [smul_zero] using hstar
  have hLsub : L ⊆ closedBall (0:E) 1 := by
    intro x hx
    have hh : R * ‖x‖ ≤ R := by
      have := hKR hx
      simpa [f,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR] using this
    exact mem_closedBall.2 (by rw [dist_zero_right]; exact (mul_le_mul_iff_right₀ hR).1 (by simpa [mul_comm] using hh))
  have hLvol : (volume:Measure E) L ≠ 0 := by
    have hv := ConvexDistancePolar.volume_affinity_preimage K hK.measurableSet (0:E) R hR
    simp only [zero_add] at hv
    change (volume:Measure E) L = _ at hv
    rw [hv]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne' hvol
  have hmap : (ConvexDistancePolar.normalizedVolume L).map f = ConvexDistancePolar.normalizedVolume K := by
    simpa only [zero_add] using ConvexDistancePolar.normalizedVolume_map_affinity K hK.measurableSet (0:E) R hR
  have hLc : (∫ x:E, x ∂ConvexDistancePolar.normalizedVolume L)=0 := by
    rw [←hmap,integral_map hf.measurable.aemeasurable (show Continuous (fun x:E => x) from continuous_id).aestronglyMeasurable] at hcenter
    change (∫ x:E, R•x ∂ConvexDistancePolar.normalizedVolume L)=0 at hcenter
    rw [integral_smul,smul_eq_zero] at hcenter
    exact hcenter.resolve_left hR.ne'
  obtain ⟨hv,hcmp⟩ := closedStarBody_power_variance_of_energy_signs L hL hL0 hLstar hLsub hd hLvol hLc hp1 hp2 hEnergy
  let k := ((powerUnitBallProb : Measure E) L).toReal^(2/(Module.finrank ℝ E:ℝ))
  let t := √k
  have ht : 0<t := Real.sqrt_pos.2 (power_volume_matching_ball L hL.measurableSet hLsub (by omega) hLvol).1
  let B := closedBall (0:E) (R*t)
  let B₀ := closedBall (0:E) t
  change (volume:Measure E) B₀ = (volume:Measure E) L at hv
  have hpre : f ⁻¹' B = B₀ := by
    simpa only [zero_add] using ConvexDistancePolar.affinity_preimage_closedBall (0:E) R t hR
  have hBmap : (ConvexDistancePolar.normalizedVolume B₀).map f = ConvexDistancePolar.normalizedVolume B := by
    rw [←hpre]
    simpa only [zero_add] using ConvexDistancePolar.normalizedVolume_map_affinity B isClosed_closedBall.measurableSet (0:E) R hR
  have V1 := ConvexDistancePolar.volume_affinity_preimage B isClosed_closedBall.measurableSet (0:E) R hR
  have V2 := ConvexDistancePolar.volume_affinity_preimage K hK.measurableSet (0:E) R hR
  simp only [zero_add] at V1 V2
  change (volume:Measure E) (f ⁻¹' B)=_ at V1
  change (volume:Measure E) L=_ at V2
  rw [hpre,hv,V2] at V1
  let w := ENNReal.ofReal ((R^Module.finrank ℝ E)⁻¹)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hVeq : (volume:Measure E) B = (volume:Measure E) K :=
    (ENNReal.mul_right_inj hw0 hwt).1 V1.symm
  have hLt : (volume:Measure E) L ≠ ∞ := (lt_of_le_of_lt (measure_mono hLsub) measure_closedBall_lt_top).ne
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume L) :=
    ConvexDistancePolar.normalizedVolume_probability L hLvol hLt
  let _ : IsProbabilityMeasure (ConvexDistancePolar.normalizedVolume B₀) :=
    ConvexDistancePolar.normalizedVolume_probability B₀ (measure_closedBall_pos volume (0:E) ht).ne' measure_closedBall_lt_top.ne
  have hLb : ∀ᵐ x ∂ConvexDistancePolar.normalizedVolume L, ‖x‖ ≤ 1 := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem L hL.measurableSet] with x hx
    simpa [mem_closedBall,dist_zero_right] using hLsub hx
  have hBb : ∀ᵐ x ∂ConvexDistancePolar.normalizedVolume B₀, ‖x‖ ≤ t := by
    filter_upwards [ConvexDistancePolar.normalizedVolume_ae_mem B₀ isClosed_closedBall.measurableSet] with x hx
    simpa [B₀,mem_closedBall,dist_zero_right] using hx
  have hVB : pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p =
    R^(2*p) * pairPowerVariance (ConvexDistancePolar.normalizedVolume B₀) p := by
    rw [←hBmap]
    exact boundedLaw_variance_map_dilation _ hR ht.le (by linarith) hBb
  have hVK : pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p =
    R^(2*p) * pairPowerVariance (ConvexDistancePolar.normalizedVolume L) p := by
    rw [←hmap]
    exact boundedLaw_variance_map_dilation _ hR zero_le_one (by linarith) hLb
  have hQB : (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B) =
    R^2 * (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B₀) := by
    rw [←hBmap]
    exact secondMoment_map_dilation _ hR
  have hQK : (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) =
    R^2 * (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume L) := by
    rw [←hmap]
    exact secondMoment_map_dilation _ hR
  refine ⟨R*t,mul_pos hR ht,hVeq,?_⟩
  change ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
    (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B))^p *
      pairPowerVariance (ConvexDistancePolar.normalizedVolume B) p ≤ _
  change ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume L) /
    (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B₀))^p *
      pairPowerVariance (ConvexDistancePolar.normalizedVolume B₀) p ≤ _ at hcmp
  rw [hQK,hQB,hVB,hVK,mul_div_mul_left _ _ (pow_ne_zero _ hR.ne'),←mul_assoc,
    mul_comm _ (R^(2*p)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg hR.le _)

#print axioms boundedLaw_variance_map_dilation
#print axioms secondMoment_map_dilation
#print axioms bounded_closedStarBody_power_variance_of_energy_signs
end PowerDistance
