/- SPDX-License-Identifier: MIT -/
import ShiftedMixedBoundaryDerivative
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open Set Metric MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dilationBallIntegral_eq_raw (R : ℝ) (hR : 0<R) (J : E→ℝ) :
    (∫ y : E, J y ∂(powerDilationBallProb R : Measure E)) =
      (((volume:Measure E) (closedBall (0:E) 1))⁻¹).toReal *
        ∫ y : E in closedBall (0:E) 1, J (R•y) := by
  unfold powerDilationBallProb
  rw [(measurableEmbedding_const_smul₀ hR.ne' : MeasurableEmbedding (fun y : E => R•y)).integral_map]
  unfold powerUnitBallProb
  rw [integral_smul_measure,smul_eq_mul]

theorem scaledShiftedBallPotential_hasDerivAt (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a p : ℝ} (hR : 0<R) (ha : 0≤a)
    (hp1 : 1/2≤p) (hp2 : p≤1) (r : ℝ) :
    HasDerivAt (scaledShiftedBallPotential e R a p)
      (∫ y : E, shiftedBoundaryDeriv e y a p r ∂(powerDilationBallProb R : Measure E)) r := by
  have hF : scaledShiftedBallPotential e R a p =
      fun s : ℝ => (((volume:Measure E) (closedBall (0:E) 1))⁻¹).toReal *
        (∫ y : E in closedBall (0:E) 1, shiftedSquaredProfile a p (‖s•e-R•y‖^2)) := by
    funext s
    exact dilationBallIntegral_eq_raw R hR _
  rw [hF,dilationBallIntegral_eq_raw R hR]
  exact (shiftedRawBallPotential_hasDerivAt e he hd hR ha hp1 hp2 r).const_mul _

theorem scaledMixedBallPotential_hasDerivAt (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) {R a b p q : ℝ} (hR : 0<R) (ha : 0≤a) (hb : 0≤b)
    (hp1 : 1/2≤p) (hp2 : p≤1) (hq1 : 1/2≤q) (hq2 : q≤1) (r : ℝ) :
    HasDerivAt (scaledMixedBallPotential e R a b p q)
      (∫ y : E, mixedBoundaryDeriv e y a b p q r ∂(powerDilationBallProb R : Measure E)) r := by
  have hF : scaledMixedBallPotential e R a b p q =
      fun s : ℝ => (((volume:Measure E) (closedBall (0:E) 1))⁻¹).toReal *
        (∫ y : E in closedBall (0:E) 1, shiftedSquaredProfile a p (‖s•e-R•y‖^2)*
          shiftedSquaredProfile b q (‖s•e-R•y‖^2)) := by
    funext s
    exact dilationBallIntegral_eq_raw R hR _
  rw [hF,dilationBallIntegral_eq_raw R hR]
  exact (mixedRawBallPotential_hasDerivAt e he hd hR ha hb hp1 hp2 hq1 hq2 r).const_mul _

#print axioms dilationBallIntegral_eq_raw
#print axioms scaledShiftedBallPotential_hasDerivAt
#print axioms scaledMixedBallPotential_hasDerivAt
end
end PowerDistance
