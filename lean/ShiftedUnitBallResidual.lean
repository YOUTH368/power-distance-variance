/- SPDX-License-Identifier: MIT -/
import ActualUnitBallPotentialResidual
import ShiftedNormalizedBoundaryDerivative
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar

theorem powerDilationBallProb_one_eq_unit :
    (powerDilationBallProb 1:Measure E)=unitBallProb := by
  unfold powerDilationBallProb
  simp only [one_smul]
  change Measure.map id (powerUnitBallProb : Measure E)=unitBallProb
  rw [Measure.map_id]
  rfl

def shiftedUnitBoundaryFactor (e:E) (a p:ℝ) : ℝ :=
  ∫ y:E, shiftedBoundaryDeriv e y a p 1 ∂(unitBallProb:Measure E)

def mixedUnitBoundaryFactor (e:E) (a b p q:ℝ) : ℝ :=
  ∫ y:E, mixedBoundaryDeriv e y a b p q 1 ∂(unitBallProb:Measure E)

/-- All analytic data for the actual radial potential residual of one shifted
observable are now discharged. Here p is the squared-distance exponent. -/
theorem shiftedUnitBall_residual (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a p:ℝ} (ha:0≤a) (hp1:1/2≤p) (hp2:p≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β (shiftedBallObservable a p)
        (shiftedUnitBoundaryFactor e a p) G|≤ε*G := by
  have hJ := shiftedBallObservable_continuous a (show 0<p by linarith)
  have hProfile := shiftedSquaredProfile_continuous a p (show 0≤p by linarith)
  have hc : Continuous (scaledShiftedBallPotential e 1 a p) :=
    scaledSquaredBallPotential_continuous e he 1 (shiftedSquaredProfile a p) hProfile
  have hD := scaledShiftedBallPotential_hasDerivAt e he hd
    (R:=1) (by norm_num) ha hp1 hp2 1
  rw [powerDilationBallProb_one_eq_unit] at hD
  have hD' : HasDerivAt (scaledShiftedBallPotential e 1 a p)
      (shiftedUnitBoundaryFactor e a p) 1 := hD
  have hRad (x:E) : (∫ y:E, shiftedBallObservable a p (dist x y) ∂(unitBallProb:Measure E)) =
      scaledShiftedBallPotential e 1 a p ‖x‖ := by
    have h := scaledSquaredBallPotential_actual e he 1 (shiftedSquaredProfile a p) hProfile x
    rw [powerDilationBallProb_one_eq_unit] at h
    simpa only [dist_eq_norm,shiftedBallObservable,shiftedSquaredProfile,
      scaledShiftedBallPotential] using h
  exact actualUnitBallPotential_residual (shiftedBallObservable a p)
    (scaledShiftedBallPotential e 1 a p) (shiftedUnitBoundaryFactor e a p)
    hJ hc hD' hRad hε

/-- Analogous actual local midpoint residual for the product kernel; both
shifts and both endpoints are included. -/
theorem mixedUnitBall_residual (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b p q:ℝ} (ha:0≤a) (hb:0≤b) (hp1:1/2≤p) (hp2:p≤1)
    (hq1:1/2≤q) (hq2:q≤1) {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      let α:=normalizedVolume K
      let β:Measure E:=unitBallProb
      let G:=(∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      |pairObservableLocalResidual α β
        (fun r => shiftedBallObservable a p r*shiftedBallObservable b q r)
        (mixedUnitBoundaryFactor e a b p q) G|≤ε*G := by
  have hJ := (shiftedBallObservable_continuous a (show 0<p by linarith)).mul
    (shiftedBallObservable_continuous b (show 0<q by linarith))
  let J := fun z => shiftedSquaredProfile a p z*shiftedSquaredProfile b q z
  have hProfile : Continuous J :=
    (shiftedSquaredProfile_continuous a p (show 0≤p by linarith)).mul
      (shiftedSquaredProfile_continuous b q (show 0≤q by linarith))
  have hc : Continuous (scaledMixedBallPotential e 1 a b p q) :=
    scaledSquaredBallPotential_continuous e he 1 J hProfile
  have hD := scaledMixedBallPotential_hasDerivAt e he hd
    (R:=1) (by norm_num) ha hb hp1 hp2 hq1 hq2 1
  rw [powerDilationBallProb_one_eq_unit] at hD
  have hD' : HasDerivAt (scaledMixedBallPotential e 1 a b p q)
      (mixedUnitBoundaryFactor e a b p q) 1 := hD
  have hRad (x:E) : (∫ y:E, shiftedBallObservable a p (dist x y)*
      shiftedBallObservable b q (dist x y) ∂(unitBallProb:Measure E)) =
      scaledMixedBallPotential e 1 a b p q ‖x‖ := by
    have h := scaledSquaredBallPotential_actual e he 1 J hProfile x
    rw [powerDilationBallProb_one_eq_unit] at h
    simpa only [dist_eq_norm,shiftedBallObservable,shiftedSquaredProfile,J,
      scaledMixedBallPotential] using h
  exact actualUnitBallPotential_residual (fun r => shiftedBallObservable a p r*shiftedBallObservable b q r)
    (scaledMixedBallPotential e 1 a b p q) (mixedUnitBoundaryFactor e a b p q)
    hJ hc hD' hRad hε

#print axioms powerDilationBallProb_one_eq_unit
#print axioms shiftedUnitBall_residual
#print axioms mixedUnitBall_residual
end
end PowerDistance
