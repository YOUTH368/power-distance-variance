/- SPDX-License-Identifier: MIT -/
import RadialBallPowerPotential
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open Set Metric MeasureTheory Real Filter
open scoped InnerProductSpace ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual normalized radial distance-power potential, in unsquared
radius r. Its continuity is needed by the measure-level Jensen bridge. -/
def normalizedBallPowerPotential (e : E) (q r : ℝ) : ℝ :=
  (∫ y : E in closedBall (0:E) 1, ‖r • e-y‖^q) /
    (volume : Measure E).real (closedBall (0:E) 1)

/-- Local dominated-convergence proof, with an explicit constant bound
on every radius neighborhood and the unit ball. -/
theorem normalizedBallPowerPotential_continuous (e : E) (he : ‖e‖=1)
    {q : ℝ} (hq : 0 ≤ q) :
    Continuous (normalizedBallPowerPotential e q) := by
  let μ := (volume:Measure E).restrict (closedBall (0:E) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let F : ℝ → E → ℝ := fun r y => ‖r • e-y‖^q
  have hCont : Continuous (fun r : ℝ => ∫ y, F r y ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply continuousAt_of_dominated (bound:=fun _ : E => (|r|+2)^q)
    · exact Eventually.of_forall (fun s => ((Real.continuous_rpow_const hq).comp
        ((continuous_const.sub continuous_id).norm)).aestronglyMeasurable)
    · filter_upwards [Metric.ball_mem_nhds r (by norm_num : 0<(1:ℝ))] with s hs
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=closedBall (0:E) 1) measurableSet_closedBall] with y hy
      change ‖F s y‖  ≤  (|r|+2)^q
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hq
      have hyN : ‖y‖  ≤  1 := by simpa [mem_closedBall,dist_zero_right] using hy
      have hsN : |s-r| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hs
      have habs : |s|  ≤  |r|+1 := by
        calc
          _ = |(s-r)+r| := by ring_nf
          _  ≤  |s-r|+|r| := abs_add_le _ _
          _  ≤  _ := by linarith
      calc
        _  ≤  ‖s•e‖+‖y‖ := norm_sub_le _ _
        _  ≤  |r|+2 := by rw [norm_smul,Real.norm_eq_abs,he,mul_one];linarith
    · exact integrable_const _
    · exact ae_of_all _ (fun y => ((Real.continuous_rpow_const hq).comp
        (((continuous_id.smul continuous_const).sub continuous_const).norm)).continuousAt)
  exact hCont.div_const _

theorem normalizedBallPowerPotential_sq_eq (e : E) (q u : ℝ) :
    normalizedBallPowerPotential e q (√u) =
      ((volume:Measure E).real (closedBall (0:E) 1))⁻¹ * radialBallPowerPotential e q u := by
  unfold normalizedBallPowerPotential radialBallPowerPotential
  ring

theorem normalizedBallPowerPotential_concave_sq (e : E) (he : ‖e‖=1)
    (hd : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (fun u => normalizedBallPowerPotential e q (√u)) := by
  have hfun : (fun u => normalizedBallPowerPotential e q (√u)) =
      fun u => ((volume:Measure E).real (closedBall (0:E) 1))⁻¹ *
        radialBallPowerPotential e q u :=
    funext (normalizedBallPowerPotential_sq_eq e q)
  rw [hfun]
  exact (radialBallPowerPotential_concave e he hd hq1 hq2).smul (by positivity)

theorem normalizedBallPowerPotential_convex_sq (e : E) (he : ‖e‖=1)
    (hd : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 2 ≤ q) :
    ConvexOn ℝ (Ici 0) (fun u => normalizedBallPowerPotential e q (√u)) := by
  have hfun : (fun u => normalizedBallPowerPotential e q (√u)) =
      fun u => ((volume:Measure E).real (closedBall (0:E) 1))⁻¹ *
        radialBallPowerPotential e q u :=
    funext (normalizedBallPowerPotential_sq_eq e q)
  rw [hfun]
  exact (radialBallPowerPotential_convex e he hd hq).smul (by positivity)

#print axioms normalizedBallPowerPotential_continuous
#print axioms normalizedBallPowerPotential_sq_eq
#print axioms normalizedBallPowerPotential_concave_sq
#print axioms normalizedBallPowerPotential_convex_sq
end PowerDistance
