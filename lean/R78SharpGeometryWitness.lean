/- SPDX-License-Identifier: MIT -/
-- Geometry-only packaging of historical cone witnesses and affine normalization.
-- Source attribution: e7f4b6396ce796e7f7673c0669a04ebbbd401d8b.
import R78GeometryWitnessTransfer
import SharpCalibratedRawWitness
import SymmetricCalibratedRawWitness
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar OutwardTopGraph

def geometryQuadraticRadialDefect (K : Set E) : ℝ :=
  (∫ x:E, ‖x‖^2 ∂normalizedVolume K) -
  (∫ x:E, ‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1))

/-- Same sharp quadratic witness as in the historical radial-cost theorem,
with unnecessary p=1 variance imports removed. -/
theorem sharp_geometry_quadratic_witness (e:E) (he:‖e‖=1)
    (hd:2≤ Module.finrank ℝ E) :
    let B := closedBall (0:E) 1
    ∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>geometryQuadraticRadialDefect (L h)/(hausdorffDist (L h) B)^(((Module.finrank ℝ E:ℝ)+3)/2))
        (𝓝[>] 0) (𝓝 (outwardSharpMomentCoefficient e)) := by
  obtain ⟨K,C,hC,hRaw,hLim⟩ := calibrated_ambient_raw_witness e he hd
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  have hA : 2<((Module.finrank ℝ E:ℝ)+3)/2 := by linarith
  exact actual_raw_witness_moment_transfer hd K hA hC hRaw hLim

/-- The matching centrally symmetric equal-volume, centroid-zero witness
achieves exactly twice the sharp geometric moment coefficient. -/
theorem sharp_geometry_symmetric_quadratic_witness (e:E) (he:‖e‖=1)
    (hd:2≤ Module.finrank ℝ E) :
    let B := closedBall (0:E) 1
    ∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B ∧ (∀ x∈L h,-x∈L h)) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>geometryQuadraticRadialDefect (L h)/(hausdorffDist (L h) B)^(((Module.finrank ℝ E:ℝ)+3)/2))
        (𝓝[>] 0) (𝓝 (2*outwardSharpMomentCoefficient e)) := by
  obtain ⟨K,C,hC,hRaw,hLim⟩ := calibrated_ambient_symmetric_raw_witness e he hd
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  have hA : 2<((Module.finrank ℝ E:ℝ)+3)/2 := by linarith
  apply actual_symmetric_raw_witness_moment_transfer hd K hA hC
  · exact hRaw.mono fun _ hh=>⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2⟩
  · exact hRaw.mono fun _ hh=>hh.2.2.2.1
  · exact hLim
end SharpMomentGeometry
#print axioms SharpMomentGeometry.sharp_geometry_quadratic_witness
#print axioms SharpMomentGeometry.sharp_geometry_symmetric_quadratic_witness
