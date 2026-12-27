/- SPDX-License-Identifier: MIT -/
import ActualRelativeVolumeAmplitudeConverse
import ActualRelativeVolumeFullRigidity
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact sharp relative-volume saturation iff the radial amplitude
saturates and actual normalized energy correction vanishes. -/
theorem actualMixtureRelativeVolume_amplitudeEnergy_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i))
    :
    Tendsto (fun i=>shiftedMixtureVarianceDeficit (K i) lam/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ))) ↔
    Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2∂(ballDirectionProb:Measure E)) l (𝓝 0) ∧
    Tendsto (fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(geometryMismatch (K i))^2)
      l (𝓝 0) := by
  constructor
  · intro hs
    exact ⟨actualMixtureRelativeVolume_amplitude_rigidity e he hd hL lam hlam K hAdm hShell hPos hs,
      (actualMixtureRelativeVolume_saturation e he hd hL lam hlam K hAdm hShell hPos hs).2⟩
  intro ⟨hAmp,hE0⟩
  let d : ℝ := Module.finrank ℝ E
  let k := shiftedMixtureLocalFactor e lam
  let δ := fun i=>geometryMismatch (K i)
  let A := fun i=>geometryQuadraticRadialDefect (K i)/(δ i)^2
  let D := fun i=>shiftedMixtureVarianceDeficit (K i) lam/(δ i)^2
  let E' := fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(δ i)^2
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hA : Tendsto A l (𝓝 (4/d)) := by
    apply actualMixtureRelativeVolume_amplitude_converse hd K ?_ hShell hPos hAmp
    filter_upwards [hAdm] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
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
  have hUp : ∀ᶠ i in l,A i<4/d+1 := hA.eventually (Iio_mem_nhds (by linarith))
  have hRJ : Tendsto (fun i=>D i-(k*A i+E' i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let τ:=ε/(2*(4/d+1))
    have hden : 0<2*(4/d+1) := by positivity
    have hτ : 0<τ := div_pos hε hden
    have hτe : τ*(4/d+1)=ε/2 := by dsimp [τ]; field_simp
    filter_upwards [hUp,hR τ hτ] with i hi hr
    rw [Real.dist_eq,sub_zero]
    exact hr.trans_lt ((mul_lt_mul_of_pos_left hi hτ).trans_le (by linarith only [hτe,hε]))
  have hh := hRJ.add ((hA.const_mul k).add hE0)
  change Tendsto D l (𝓝 (4*k/d))
  have hf : (fun i=>D i-(k*A i+E' i)+(k*A i+E' i))=D := by funext i;ring
  rw [hf, show (0:ℝ)+(k*(4/d)+0)=4*k/d by ring] at hh
  exact hh

#print axioms actualMixtureRelativeVolume_amplitudeEnergy_iff
end
end PowerDistance
