/- SPDX-License-Identifier: MIT -/
import ClosedStarPowerRadiusLaw
import PowerDistanceMeasureScaling
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The strictly positive radial second moment of the actual unit ball. -/
theorem powerUnitBall_second_moment_pos (hd : 0 < Module.finrank ℝ E) :
    0 < ∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E) := by
  have hI : Integrable (fun x:E => ‖x‖^2) (powerUnitBallProb : Measure E) :=
    ConvexDistancePolar.unitBallProb_second_moment_finite
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg ‖x‖) hI]
  have hs : Function.support (fun x:E => ‖x‖^2) = ({0}:Set E)ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hs, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _)]
  have hz : (powerUnitBallProb : Measure E) {0}=0 :=
    ConvexDistancePolar.unitBallProb_zero_singleton hd
  rw [hz,measure_univ,tsub_zero]
  exact zero_lt_one

theorem powerDilationBall_second_moment (a : ℝ) (ha : 0≤a) :
    (∫ x : E, ‖x‖^2 ∂(powerDilationBallProb a : Measure E)) =
      a^2 * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)) := by
  unfold powerDilationBallProb
  have hF : Continuous (fun x:E => ‖x‖^2) := continuous_norm.pow 2
  rw [integral_map (by fun_prop : Measurable (fun x:E => a•x)).aemeasurable
      hF.aestronglyMeasurable]
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,mul_pow]
  rw [integral_const_mul]

theorem powerDilationBall_variance (a p : ℝ) (ha : 0≤a) (hp : 0≤p) :
    pairPowerVariance (powerDilationBallProb a : Measure E) p =
      a^(2*p) * pairPowerVariance (powerUnitBallProb : Measure E) p := by
  let η : Measure E := powerUnitBallProb
  let β : Measure E := powerDilationBallProb a
  have hη : ∀ᵐ x ∂η, ‖x‖ ≤ 1 := powerUnitBallProb_norm_bound
  have hβ : ∀ᵐ x ∂β, ‖x‖ ≤ a := powerDilationBallProb_norm_bound ha
  have h1 := boundedLaws_pairPower_integrable η η zero_le_one zero_le_one hp hη hη
  have h2 := boundedLaws_pairPower_integrable η η zero_le_one zero_le_one (show 0≤2*p by linarith) hη hη
  have h3 := boundedLaws_pairPower_integrable β β ha ha hp hβ hβ
  have h4 := boundedLaws_pairPower_integrable β β ha ha (show 0≤2*p by linarith) hβ hβ
  have hT : Measurable (fun x:E => a•x) := by fun_prop
  have hd (x y:E) : dist (a•x) (a•y)=a*dist x y := by
    simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  have hsc1 : pairPowerMoment β p = a^p * pairPowerMoment η p :=
    pairPowerMoment_map_similarity η _ hT ha hp hd
  have hsc2 : pairPowerMoment β (2*p) = a^(2*p) * pairPowerMoment η (2*p) :=
    pairPowerMoment_map_similarity η _ hT ha (by linarith) hd
  change pairPowerVariance β p = a^(2*p) * pairPowerVariance η p
  rw [pairPowerVariance_eq β p h3 h4,pairPowerVariance_eq η p h1 h2,hsc1,hsc2]
  have hsq : (a^p)^2 = a^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul ha]
    congr 1
    norm_num
    ring
  unfold momentVariance
  rw [mul_pow,hsq]
  ring

/-- Relative volume fixes the unique positive comparison radius, and the
normalized Haar measure is exactly a positive dilation of the unit-ball law. -/
theorem power_volume_matching_ball (K : Set E) (hK : MeasurableSet K)
    (hsub : K ⊆ closedBall (0:E) 1) (hd : 0<Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0) :
    let v := (powerUnitBallProb : Measure E) K
    let k := v.toReal^(2/(Module.finrank ℝ E:ℝ))
    0<k ∧ (volume : Measure E) (closedBall (0:E) (√k)) = (volume : Measure E) K ∧
      ConvexDistancePolar.normalizedVolume (closedBall (0:E) (√k)) =
        (powerDilationBallProb (√k) : Measure E) := by
  dsimp only
  let η : Measure E := powerUnitBallProb
  let v := η K
  let k := v.toReal^(2/(Module.finrank ℝ E:ℝ))
  obtain ⟨hv0,_⟩ := ConvexDistancePolar.unitBallProb_restrict_normalize K hK hsub hvol
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η K)
  obtain ⟨hk,_,hscale⟩ := ConvexDistancePolar.relative_volume_matching_scale (Module.finrank ℝ E) hd v.toReal hv
  have hr : 0 < √k := Real.sqrt_pos.2 hk
  have hvolunit : (volume : Measure E) (closedBall (0:E) 1) ≠ 0 :=
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hrel : η K = (volume : Measure E) K / (volume : Measure E) (closedBall (0:E) 1) :=
    ConvexDistancePolar.unitBallProb_apply_eq_relative_volume K hK hsub
  have hVolEq : (volume : Measure E) (closedBall (0:E) (√k)) = (volume : Measure E) K := by
    rw [Measure.addHaar_closedBall' (volume : Measure E) (0:E) hr.le,
      hscale,ENNReal.ofReal_toReal (measure_ne_top η K),hrel,div_eq_mul_inv,mul_assoc,
      ENNReal.inv_mul_cancel hvolunit measure_closedBall_lt_top.ne,mul_one]
  exact ⟨hk,hVolEq,(ConvexDistancePolar.map_smul_unitBallProb (√k) hr).symm⟩

/-- Exact ratio transfer: if the unit-ball comparison has been proved with
m equal to the second-moment multiplier, then the equal-volume ball
comparison follows with the true ratio Q(K)/Q(B). -/
theorem equalVolume_power_variance_of_unit_comparison
    (K : Set E) (hK : MeasurableSet K)
    (hsub : K ⊆ closedBall (0:E) 1) (hd : 0<Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hQ : (∫ x : E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) =
      m * ∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E))
    (hV : m^p * pairPowerVariance (powerUnitBallProb : Measure E) p ≤
      pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p) :
    let k := ((powerUnitBallProb : Measure E) K).toReal^(2/(Module.finrank ℝ E:ℝ))
    let γ := ConvexDistancePolar.normalizedVolume (closedBall (0:E) (√k))
    (volume : Measure E) (closedBall (0:E) (√k)) = (volume : Measure E) K ∧
      ((∫ x : E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
      (∫ x : E, ‖x‖^2 ∂γ))^p * pairPowerVariance γ p ≤
      pairPowerVariance (ConvexDistancePolar.normalizedVolume K) p := by
  dsimp only
  let k := ((powerUnitBallProb : Measure E) K).toReal^(2/(Module.finrank ℝ E:ℝ))
  let γ := ConvexDistancePolar.normalizedVolume (closedBall (0:E) (√k))
  obtain ⟨hk,hvolEq,hγ⟩ := power_volume_matching_ball K hK hsub hd hvol
  change 0 < k at hk
  change γ = (powerDilationBallProb (√k) : Measure E) at hγ
  have hγQ : (∫ x : E, ‖x‖^2 ∂γ) =
    k * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)) := by
    rw [hγ,powerDilationBall_second_moment _ (Real.sqrt_nonneg _),Real.sq_sqrt hk.le]
  have hγV : pairPowerVariance γ p =
    k^p * pairPowerVariance (powerUnitBallProb : Measure E) p := by
    rw [hγ,powerDilationBall_variance _ _ (Real.sqrt_nonneg _) hp,Real.sqrt_eq_rpow,
      ←Real.rpow_mul hk.le,show (1/2:ℝ)*(2*p)=p by ring]
  have hq0 := powerUnitBall_second_moment_pos (E:=E) hd
  refine ⟨hvolEq,?_⟩
  change ((∫ x : E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K) /
      (∫ x : E, ‖x‖^2 ∂γ))^p * pairPowerVariance γ p ≤ _
  rw [hQ,hγQ,hγV,show (m * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E))) /
    (k * (∫ x : E, ‖x‖^2 ∂(powerUnitBallProb : Measure E)))=m/k by field_simp [hk.ne',hq0.ne']]
  rw [←mul_assoc,←Real.mul_rpow (div_nonneg hm hk.le) hk.le,div_mul_cancel₀ m hk.ne']
  exact hV

#print axioms powerUnitBall_second_moment_pos
#print axioms powerDilationBall_second_moment
#print axioms powerDilationBall_variance
#print axioms power_volume_matching_ball
#print axioms equalVolume_power_variance_of_unit_comparison
end PowerDistance
