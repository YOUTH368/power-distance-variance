/- SPDX-License-Identifier: MIT -/
import PowerDistanceClosedStarFinal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The actual quadratic projected moment is continuous in its direction. -/
theorem bounded_projection_secondMoment_continuous (μ : Measure E) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0≤R) (hμ : ∀ᵐ x ∂μ, ‖x‖≤R) :
    Continuous (fun v:E => ∫ x:E, ⟪x,v⟫_ℝ^2 ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : E => (R*(‖v‖+1))^2)
  · exact Eventually.of_forall (fun z => (show Continuous (fun x:E=>⟪x,z⟫_ℝ^2) by fun_prop).aestronglyMeasurable)
  · have hn : ∀ᶠ z in 𝓝 v, ‖z‖ < ‖v‖+1 :=
      continuous_norm.continuousAt (gt_mem_nhds (by linarith))
    filter_upwards [hn] with z hz
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hz.le (norm_nonneg _) hR)
  · exact integrable_const _
  · exact Eventually.of_forall (fun x => (show Continuous (fun z:E=>⟪x,z⟫_ℝ^2) by fun_prop).continuousAt)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem projection_secondMoment_smul (μ : Measure E) (c : ℝ) (v:E) :
    (∫ x:E, ⟪x,c•v⟫_ℝ^2 ∂μ) = c^2*∫ x:E, ⟪x,v⟫_ℝ^2 ∂μ := by
  simp_rw [real_inner_smul_right,mul_pow]
  rw [integral_const_mul]

/-- At the pure squared-distance endpoint, zero quartic signed energy of
bounded probability laws with equal projected means is exactly equality of
all projected quadratic moments, i.e. equality of second moment tensors. -/
theorem bounded_quarticEnergy_zero_iff_projected_secondMoment
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {R T : ℝ} (hR:0≤R) (hT:0≤T)
    (hμ : ∀ᵐ x ∂μ, ‖x‖≤R) (hν : ∀ᵐ x ∂ν, ‖x‖≤T)
    (hm : ∀ v:E, (∫ x:E, ⟪x,v⟫_ℝ ∂μ)=(∫ x:E, ⟪x,v⟫_ℝ ∂ν)) :
    signedKernelEnergy μ ν (fun z:E×E => dist z.1 z.2^(4:ℝ))=0 ↔
      ∀ v:E, (∫ x:E, ⟪x,v⟫_ℝ^2 ∂μ)=(∫ x:E, ⟪x,v⟫_ℝ^2 ∂ν) := by
  let f := fun v:E => ((∫ x:E, ⟪x,v⟫_ℝ^2 ∂μ)-(∫ x:E, ⟪x,v⟫_ℝ^2 ∂ν))^2
  have hc : Continuous f := ((bounded_projection_secondMoment_continuous μ hR hμ).sub
    (bounded_projection_secondMoment_continuous ν hT hν)).pow 2
  have hI : IntegrableOn f (closedBall (0:E) 1) := hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
  have hdira (v:E) : signedKernelEnergy μ ν (directionalPowerKernel E 4 v)=6*f v := by
    rw [directionalPowerKernel_eq,projectedPowerKernel_four]
    exact signedQuarticEnergy_eq μ ν (fun x=>⟪x,v⟫_ℝ)
      (boundedLaw_projection_fourthMoments μ hR hμ v)
      (boundedLaw_projection_fourthMoments ν hT hν v) (hm v)
  have hambient := ambientEnergy_directional_eq E μ ν (by norm_num : (0:ℝ)<4) e he
    (boundedLaws_pairPower_integrable μ μ hR hR (by norm_num : (0:ℝ)≤4) hμ hμ)
    (boundedLaws_pairPower_integrable ν ν hT hT (by norm_num : (0:ℝ)≤4) hν hν)
    (boundedLaws_pairPower_integrable μ ν hR hT (by norm_num : (0:ℝ)≤4) hμ hν)
  simp_rw [hdira] at hambient
  rw [integral_const_mul] at hambient
  have hmass : 0<ballDirectionMoment 4 e := ballDirectionMoment_pos e he hd 4 (by norm_num)
  constructor
  · intro hzero
    rw [hzero,zero_mul] at hambient
    have hz : ∫ v in closedBall (0:E) 1, f v = 0 := by linarith
    have hin (v:E) (hv:‖v‖<1) : f v=0 := by
      by_contra hn
      have hs : IsOpen (Function.support f ∩ ball (0:E) 1) := hc.isOpen_support.inter isOpen_ball
      have hv' : v∈ Function.support f ∩ ball (0:E) 1 := ⟨hn,by simpa [mem_ball,dist_zero_right] using hv⟩
      have hp : 0 < (volume:Measure E) (Function.support f ∩ ball (0:E) 1) := hs.measure_pos volume ⟨v,hv'⟩
      have hpr : 0 < (volume.restrict (closedBall (0:E) 1):Measure E) (Function.support f) := by
        rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
        exact hp.trans_le (measure_mono (inter_subset_inter_right _ ball_subset_closedBall))
      have hpos := (integral_pos_iff_support_of_nonneg (μ:=volume.restrict (closedBall (0:E) 1))
        (fun v=>sq_nonneg _) hI).2 hpr
      exact hpos.ne' hz
    intro v
    let c := (1+‖v‖)⁻¹
    have hc0 : 0<c := by dsimp [c]; positivity
    have hcv : ‖c•v‖<1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc0]
      dsimp [c]
      rw [inv_mul_eq_div]
      exact (div_lt_one (by positivity)).2 (by linarith)
    have hv := hin (c•v) hcv
    unfold f at hv
    have hsub := sq_eq_zero_iff.mp hv
    rw [projection_secondMoment_smul,projection_secondMoment_smul] at hsub
    exact (mul_left_cancel₀ (pow_ne_zero 2 hc0.ne') (sub_eq_zero.mp hsub))
  · intro h
    have hz : ∫ v in closedBall (0:E) 1, f v=0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall (fun v=>by change f v=0; simp [f,h v])
    rw [hz,mul_zero] at hambient
    exact (mul_eq_zero.mp hambient).resolve_right hmass.ne'

#print axioms bounded_projection_secondMoment_continuous
#print axioms projection_secondMoment_smul
#print axioms bounded_quarticEnergy_zero_iff_projected_secondMoment
end
end PowerDistance
