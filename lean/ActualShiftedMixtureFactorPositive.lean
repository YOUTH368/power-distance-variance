/- SPDX-License-Identifier: MIT -/
import UniformShiftedMixtureEnergyBound
import ActualShiftedBoundaryPositive
set_option warningAsError true
set_option maxHeartbeats 600000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance (L : ℝ) : MetricSpace (ShiftParams L) :=
  inferInstanceAs (MetricSpace {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})
local instance (L : ℝ) : SecondCountableTopology (ShiftParams L) :=
  inferInstanceAs (SecondCountableTopology {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})

/-- The actual local coefficient for every nonzero finite mixture of
shifted powers is strictly positive. The compact parameter family ensures
integrability without assumptions on the measure's support or density. -/
theorem actualShiftedMixtureLocalFactor_pos (e:E) (he:‖e‖=1) (hd:2 ≤ Module.finrank ℝ E)
    {L:ℝ} (hL:0 ≤ L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0) :
    0 < shiftedMixtureLocalFactor e lam := by
  let U := fun z : ShiftParams L × ShiftParams L =>
    shiftedMixedLocalFactor e z.1.val.1 z.2.val.1 (z.1.val.2/2) (z.2.val.2/2)
  let ν := lam.prod lam
  have hc : IsCompact (univ : Set (ShiftParams L × ShiftParams L)) := by
    rw [←univ_prod_univ]
    exact (shiftParams_compact L).prod (shiftParams_compact L)
  have hU : Integrable U ν := by
    rw [←integrableOn_univ]
    exact (shiftedMixture_factor_continuous e he hd hL).continuousOn.integrableOn_compact hc
  have hp (z : ShiftParams L × ShiftParams L) : 0 < U z :=
    actualShiftedBoundaryFactor_pos e he hd z.1.property.1 z.2.property.1
      (by have := z.1.property.2.2.1; linarith)
      (by have := z.1.property.2.2.2; linarith)
      (by have := z.2.property.2.2.1; linarith)
      (by have := z.2.property.2.2.2; linarith)
  have hs : Function.support U = Set.univ := by
    ext z
    simp [Function.mem_support,(hp z).ne']
  have hnonzero : ν Set.univ ≠ 0 := by
    rw [←Set.univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr hlam) (Measure.measure_univ_ne_zero.mpr hlam)
  unfold shiftedMixtureLocalFactor
  change 0 < ∫ z,U z ∂ν
  rw [integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hU,hs]
  exact bot_lt_iff_ne_bot.mpr hnonzero
#print axioms actualShiftedMixtureLocalFactor_pos
end
end PowerDistance
