/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureGeometryWitness
import ActualGeometricSaturation
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftedMixtureHausdorffRatio (K:Set E) {L:ℝ} (lam:Measure (ShiftParams L)) : ℝ :=
  shiftedMixtureVarianceDeficit K lam/
  (geometryHausdorffHeight K)^(((Module.finrank ℝ E:ℝ)+3)/2)

/-- Exact actual calibrated outward profile rigidity for arbitrary finite
nonzero positive compact mixtures at their sharp Hausdorff coefficient. -/
theorem actualShiftedMixtureHausdorff_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedMixtureHausdorffRatio (K i) lam) l
      (𝓝 (shiftedMixtureLocalFactor e₀ lam*outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedMixtureVarianceDeficit S lam)
    (actualShiftedMixtureLocalFactor_pos e₀ he₀ hd hL lam hlam)
    (actualOutwardCoefficient_pos e₀ hd).le hAdm hCenter hPos hH
    (fun ε hε=>geometryMomentRatio_eventual_lower e₀ he₀ hd K hAdm hPos hH hε)
    (fun ε hε=>actualShiftedMixtureLocalLower e₀ he₀ hd hL lam hε) hD
  exact geometry_moment_optimal_profile_rigidity e₀ he₀ hd K hAdm hPos hH hRatio

theorem actualShiftedMixtureSymmetricHausdorff_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedMixtureHausdorffRatio (K i) lam) l
      (𝓝 (shiftedMixtureLocalFactor e₀ lam*(2*outwardSharpMomentCoefficient e₀)))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i ∧ (1+geometryHausdorffHeight (K i))•(-e i)∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) ∧
      Tendsto (fun i=>axisTopResidual (K i) (-e i) (by simpa only [norm_neg] using he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedMixtureVarianceDeficit S lam)
    (actualShiftedMixtureLocalFactor_pos e₀ he₀ hd hL lam hlam)
    (mul_nonneg zero_le_two (actualOutwardCoefficient_pos e₀ hd).le) hAdm hCenter hPos hH
    (fun ε hε=>geometrySymmetricMomentRatio_eventual_lower e₀ he₀ hd K hAdm hSym hPos hH hε)
    (fun ε hε=>actualShiftedMixtureLocalLower e₀ he₀ hd hL lam hε) hD
  exact geometry_symmetric_moment_optimal_antipodal_rigidity e₀ he₀ hd K hAdm hSym hPos hH hRatio

#print axioms actualShiftedMixtureHausdorff_profile_rigidity
#print axioms actualShiftedMixtureSymmetricHausdorff_profile_rigidity
end
end PowerDistance
