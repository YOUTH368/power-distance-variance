/- SPDX-License-Identifier: MIT -/
import ActualAngularSaturationIff
import Mathlib.Topology.TietzeExtension
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous sphere tests and bounded continuous ambient tests have
identical restrictions, by compactness and Tietze extension. -/
theorem sphereContinuous_boundedExtension (f:ContinuousMap (sphere (0:E) 1) ℝ) :
    ∃ T:BoundedContinuousFunction E ℝ, ∀ u:sphere (0:E) 1,T u=f u := by
  let _ : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨T,_,hT⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact f) isClosed_sphere
  refine ⟨T,fun u=>?_⟩
  exact congrArg (fun g:BoundedContinuousFunction (sphere (0:E) 1) ℝ=>g u) hT

#print axioms sphereContinuous_boundedExtension
end
end PowerDistance
