/- SPDX-License-Identifier: MIT -/
import SharpSaturationCorrectionLimit
import ActualShiftedMixtureLowerLaws
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For an actual near-sharp relative-volume sequence of centroid-star
bodies, moment saturation and vanishing normalized integrated correction
follow without an assumed radial density or analytic expansion premise. -/
theorem actualMixtureRelativeVolume_saturation
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i))
    (hD:Tendsto (fun i=>shiftedMixtureVarianceDeficit (K i) lam/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)))) :
    Tendsto (fun i=>geometryQuadraticRadialDefect (K i)/(geometryMismatch (K i))^2) l
      (𝓝 (4/(Module.finrank ℝ E:ℝ))) ∧
    Tendsto (fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(geometryMismatch (K i))^2)
      l (𝓝 0) := by
  let d : ℝ := Module.finrank ℝ E
  let k := shiftedMixtureLocalFactor e lam
  let δ := fun i=>geometryMismatch (K i)
  let A := fun i=>geometryQuadraticRadialDefect (K i)/(δ i)^2
  let D := fun i=>shiftedMixtureVarianceDeficit (K i) lam/(δ i)^2
  let E' := fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(δ i)^2
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hk : 0<k := actualShiftedMixtureLocalFactor_pos e he hd hL lam hlam
  have hD' : Tendsto D l (𝓝 (k*(4/d))) := by
    have hEq : 4*k/d=k*(4/d) := by ring
    change Tendsto D l (𝓝 (4*k/d)) at hD
    rwa [hEq] at hD
  have hMin : ∀ ε>0,∀ᶠ i in l,4/d-ε≤A i := by
    intro ε hε
    let τ:=min (ε/4) (1/d)
    have hτ : 0<τ := lt_min (by positivity) (by positivity)
    have hτd : τ≤1/d := min_le_right _ _
    have hτε : τ≤ε/4 := min_le_left _ _
    obtain ⟨h,hh,hMoment⟩ := actualUnitBallRelativeVolumeMoment_shell_lower (E:=E)
      (show 0<Module.finrank ℝ E by omega) hτ hτd
    filter_upwards [hAdm,hShell h hh,hPos] with i ha hs hp
    have h := hMoment (K i) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hs.1 hs.2
    change (4/d-4*τ)*(δ i)^2≤geometryQuadraticRadialDefect (K i) at h
    have hq := (le_div_iff₀ (sq_pos_of_pos hp)).mpr h
    exact (by linarith only [hτε] : 4/d-ε≤4/d-4*τ).trans hq
  have hE : ∀ᶠ i in l,0≤E' i := by
    filter_upwards [hAdm,hShell 1 zero_lt_one] with i ha hs
    have hSub : K i⊆closedBall (0:E) 2 := hs.2.trans (closedBall_subset_closedBall (by norm_num))
    have hBound : Bornology.IsBounded (K i) := isBounded_closedBall.subset hSub
    have hvol0 : (volume:Measure E) (K i)≠0 := ha.2.2.2.1.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    let α:=normalizedVolume (K i)
    let _ : IsProbabilityMeasure α := normalizedVolume_probability _ hvol0 hBound.measure_lt_top.ne
    have hα : ∀ᵐ x:E∂α,‖x‖≤2 :=
      normalizedVolume_norm_bound_of_subset _ ha.1.measurableSet hSub
    exact div_nonneg (shiftedMixtureEnergyCorrection_nonneg hd α hα ha.2.2.2.2 lam) (sq_nonneg _)
  have hR : ∀ ε>0,∀ᶠ i in l,|D i-(k*A i+E' i)|≤ε*A i := by
    intro ε hε
    obtain ⟨h,hh,hExp⟩ := actualShiftedMixtureLocalExpansion e he hd hL lam hε
    filter_upwards [hAdm,hShell h hh,hPos] with i ha hs hp
    have hr := hExp (K i) ha.1 ha.2.2.2.1 hs.1 hs.2
    change |shiftedMixtureVarianceDeficit (K i) lam-
      (k*geometryQuadraticRadialDefect (K i)+shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam)|≤
      ε*geometryQuadraticRadialDefect (K i) at hr
    have hq := div_le_div_of_nonneg_right hr (sq_nonneg (δ i))
    dsimp only [D,A,E']
    rw [←mul_div_assoc,←add_div,←sub_div,abs_div,abs_of_nonneg (sq_nonneg (δ i)),←mul_div_assoc]
    exact hq
  exact sharpSaturation_correction_limit hk (by positivity : 0≤4/d) hMin hE hR hD'

#print axioms actualMixtureRelativeVolume_saturation
end
end PowerDistance
