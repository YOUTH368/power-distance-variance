/- SPDX-License-Identifier: MIT -/
import ActualGeometricSaturation
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shiftedPairCovarianceDeficit (K:Set E) (a b s t:ℝ) : ℝ :=
    pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
    pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t)

def shiftedPairCovarianceHausdorffRatio (K:Set E) (a b s t:ℝ) : ℝ :=
  shiftedPairCovarianceDeficit K a b s t/
  (geometryHausdorffHeight K)^(((Module.finrank ℝ E:ℝ)+3)/2)

theorem shiftedPairGeometry_shell_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0,∀ S:Set E,IsClosed S →
      (volume:Measure E) S=volume (closedBall (0:E) 1) →
      closedBall (0:E) (1-h)⊆S → S⊆closedBall (0:E) (1+h) →
      (∫ x:E,x ∂normalizedVolume S)=0 →
      (shiftedMixedLocalFactor e a b s t-ε)*geometryQuadraticRadialDefect S≤
        shiftedPairCovarianceDeficit S a b s t :=
  actualShiftedLocalCovariance_lower e he hd ha hb hs0 hs1 ht0 ht1 hε

/-- For a genuinely covariance-optimal convex family, the sharp moment
profile is saturated. Thus the unique type of leading shape perturbation
is an outward calibrated tip in actual Haar L². -/
theorem actualShiftedHausdorff_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedPairCovarianceHausdorffRatio (K i) a b s t) l
      (𝓝 (shiftedMixedLocalFactor e₀ a b s t*outwardSharpMomentCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedPairCovarianceDeficit S a b s t)
    (actualShiftedBoundaryFactor_pos e₀ he₀ hd ha hb hs0 hs1 ht0 ht1)
    (actualOutwardCoefficient_pos e₀ hd).le hAdm hCenter hPos hH
    (fun ε hε=>geometryMomentRatio_eventual_lower e₀ he₀ hd K hAdm hPos hH hε)
    (fun ε hε=>shiftedPairGeometry_shell_lower e₀ he₀ hd ha hb hs0 hs1 ht0 ht1 hε) hD
  exact geometry_moment_optimal_profile_rigidity e₀ he₀ hd K hAdm hPos hH hRatio

theorem actualShiftedSymmetricHausdorff_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,geometryAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hCenter:∀ᶠ i in l,(∫ x:E,x ∂normalizedVolume (K i))=0)
    (hPos:∀ᶠ i in l,0<geometryHausdorffHeight (K i))
    (hH:Tendsto (fun i=>geometryHausdorffHeight (K i)) l (𝓝 0))
    (hD:Tendsto (fun i=>shiftedPairCovarianceHausdorffRatio (K i) a b s t) l
      (𝓝 (shiftedMixedLocalFactor e₀ a b s t*(2*outwardSharpMomentCoefficient e₀)))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+geometryHausdorffHeight (K i))•e i∈K i ∧ (1+geometryHausdorffHeight (K i))•(-e i)∈K i) ∧
      Tendsto (fun i=>axisTopResidual (K i) (e i) (he i) (geometryHausdorffHeight (K i))) l (𝓝 0) ∧
      Tendsto (fun i=>axisTopResidual (K i) (-e i) (by simpa only [norm_neg] using he i) (geometryHausdorffHeight (K i))) l (𝓝 0) := by
  have hRatio := actualGeometricSaturation_of_shell_lower K (fun S=>shiftedPairCovarianceDeficit S a b s t)
    (actualShiftedBoundaryFactor_pos e₀ he₀ hd ha hb hs0 hs1 ht0 ht1)
    (mul_nonneg zero_le_two (actualOutwardCoefficient_pos e₀ hd).le) hAdm hCenter hPos hH
    (fun ε hε=>geometrySymmetricMomentRatio_eventual_lower e₀ he₀ hd K hAdm hSym hPos hH hε)
    (fun ε hε=>shiftedPairGeometry_shell_lower e₀ he₀ hd ha hb hs0 hs1 ht0 ht1 hε) hD
  exact geometry_symmetric_moment_optimal_antipodal_rigidity e₀ he₀ hd K hAdm hSym hPos hH hRatio

#print axioms shiftedPairGeometry_shell_lower
#print axioms actualShiftedHausdorff_profile_rigidity
#print axioms actualShiftedSymmetricHausdorff_profile_rigidity
end
end PowerDistance
