/- SPDX-License-Identifier: MIT -/
import ActualUnitRadialProfile
import ActualAngularMarginal
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual arbitrary unit-volume star profile is the angular marginal
density of the full body, not just of a half-body or smooth family. -/
theorem actual_unitRadialProfile_angular_law (K:Set E) (hK:IsClosed K) (h0:0∈K)
    (hstar:StarConvex ℝ 0 K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1)) (hd:0<Module.finrank ℝ E) :
    (normalizedVolume K).map rayDirection =
      (ballDirectionProb:Measure E).withDensity (fun u=>ENNReal.ofReal (unitRadialProfile K u)) := by
  obtain ⟨hL,hL0,hLs,hLsub,hLvol,_,_⟩ := unitRadialHalf_data K hK h0 hstar hsub hv hd
  exact normalizedDilation_direction_density (unitRadialHalf K) K hL hL0 hLs hLsub
    hd hLvol hK.measurableSet 2 (by norm_num) rfl

#print axioms actual_unitRadialProfile_angular_law
end
end PowerDistance
