/- SPDX-License-Identifier: MIT -/
import RelativeVolumeAmplitudeSaturation
import ActualMixtureRelativeVolumeSaturation
import ActualUnitRadialAngularLaw
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry
open scoped Topology ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def unitRadialSignedDefect (K:Set E) (u:E) : ℝ :=
  (unitRadialProfile K u-1)/(2*geometryMismatch K)

/-- Actual sharp relative-volume saturation forces constant absolute
amplitude of the normalized directional defect in actual angular L².
No supplied radial density or Taylor law is required. -/
theorem actualMixtureRelativeVolume_amplitude_rigidity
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
    Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2
      ∂(ballDirectionProb:Measure E)) l (𝓝 0) := by
  let σ:Measure E:=ballDirectionProb
  let d:ℝ:=Module.finrank ℝ E
  let g:=fun i=>unitRadialProfile (K i)
  have hd0:0<d := by dsimp [d];exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hd1:0<Module.finrank ℝ E := by omega
  have hData:∀ᶠ i in l,Integrable (g i) σ ∧ Integrable (fun x=>(g i x)^(1+2/d)) σ ∧
      Integrable (fun x=>(g i x-1)^2) σ ∧ (∫ x,g i x∂σ)=1 ∧
      geometryMismatch (K i)=(∫ x,|g i x-1|∂σ)/2 ∧
      geometryQuadraticRadialDefect (K i)=(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂σ)-1) := by
    filter_upwards [hAdm,hShell 1 zero_lt_one] with i ha hs
    have hSub : K i⊆closedBall (0:E) 2 := hs.2.trans (closedBall_subset_closedBall (by norm_num))
    exact (actual_unitRadialProfile_data (K i) ha.1 ha.2.1 ha.2.2.1 hSub ha.2.2.2.1 hd1).2.2
  have hClose : ∀ ρ>0,∀ᶠ i in l,∀ᵐ x∂σ,|g i x-1|<ρ := by
    intro ρ hρ
    obtain ⟨h,hh,hh1,hC⟩ := actual_unitRadialProfile_shell_closeness (E:=E) hd1 hρ
    filter_upwards [hAdm,hShell h hh] with i ha hs
    exact hC (K i) ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hs.1 hs.2
  have hP : ∀ᶠ i in l,0<(∫ x,|g i x-1|∂σ)/2 := by
    filter_upwards [hPos,hData] with i hp hdata
    rwa [←hdata.2.2.2.2.1]
  have hG := (actualMixtureRelativeVolume_saturation e he hd hL lam hlam K hAdm hShell hPos hD).1
  have hG' : Tendsto (fun i=>(d/(d+2))*((∫ x,(g i x)^(1+2/d)∂σ)-1)/
    ((∫ x,|g i x-1|∂σ)/2)^2) l (𝓝 (4/d)) := by
    apply hG.congr'
    filter_upwards [hData] with i hdata
    rw [hdata.2.2.2.2.1,hdata.2.2.2.2.2]
  have h := relativeVolume_radialAmplitude_saturation σ d hd0 g
    (hData.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) hClose hP hG'
  apply h.congr'
  filter_upwards [hData] with i hdata
  have hδ : 2*geometryMismatch (K i)=(∫ x,|g i x-1|∂σ) := by
    rw [hdata.2.2.2.2.1];ring
  simp_rw [unitRadialSignedDefect,hδ]
  rfl

#print axioms actualMixtureRelativeVolume_amplitude_rigidity
end
end PowerDistance
