/- SPDX-License-Identifier: MIT -/
import WeakShiftedEnergy
import PairObservableMismatchEnergy
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

omit [MetricSpace E] in
theorem finite_smul_probability (d:ℝ≥0∞) (hd:d≠⊤) (μ:Measure E)
    [IsProbabilityMeasure μ] : IsFiniteMeasure (d • μ) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact hd.lt_top

theorem pairObservableCross_smul_both (d:ℝ≥0∞) (hd:d≠⊤) (μ ν:Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (J:ℝ→ℝ) :
    pairObservableCross (d•μ) (d•ν) J = d.toReal^2*pairObservableCross μ ν J := by
  let _ := finite_smul_probability d hd ν
  unfold pairObservableCross
  rw [Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul]
  ring

/-- Exact quadratic normalization after removing a common shared measure;
the signed energy divided by squared mismatch mass is the signed energy of
the two normalized positive and negative probability laws. -/
theorem pairObservableEnergy_common_smul (u μ ν : Measure E)
    [IsFiniteMeasure u] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d:ℝ≥0∞) (hd:d≠⊤) (J:ℝ→ℝ)
    (hi:Integrable (fun z:E×E=>J (dist z.1 z.2))
      ((u+d•μ+d•ν).prod (u+d•μ+d•ν))) :
    pairObservableEnergy (u+d•μ) (u+d•ν) J = d.toReal^2*pairObservableEnergy μ ν J := by
  let _ := finite_smul_probability d hd μ
  let _ := finite_smul_probability d hd ν
  rw [pairObservableEnergy_cancel_common u (d•μ) (d•ν) J hi,
    pairObservableCross_smul_both d hd μ μ J,
    pairObservableCross_smul_both d hd ν ν J,
    pairObservableCross_smul_both d hd μ ν J]
  unfold pairObservableEnergy observableEnergy pairObservableMoment pairObservableCross
  ring

#print axioms finite_smul_probability
#print axioms pairObservableCross_smul_both
#print axioms pairObservableEnergy_common_smul
end
end PowerDistance
