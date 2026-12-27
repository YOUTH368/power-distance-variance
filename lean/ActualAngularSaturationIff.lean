/- SPDX-License-Identifier: MIT -/
import AngularMismatchPureBridge
import ActualRelativeVolumeAmplitudeEnergyIff
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Full actual angular amplitude and cancellation criterion, both ways,
for all compact supported nonzero positive parameter mixtures. -/
theorem actualMixtureRelativeVolume_angularSaturation_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i)) :
    let Sat:=Tendsto (fun i=>shiftedMixtureVarianceDeficit (K i) lam/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)))
    let Amp:=Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2∂(ballDirectionProb:Measure E)) l (𝓝 0)
    (0<lam {t:ShiftParams L | t.val.2<2} →
      (Sat ↔ Amp ∧ ∀ T:BoundedContinuousFunction E ℝ, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*T u
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) ∧
    ((∀ᵐ t ∂lam,t.val.2=2) →
      (Sat ↔ Amp ∧ ∀ v:E, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*⟪u,v⟫_ℝ^2
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) := by
  classical
  let B:=closedBall (0:E) 1
  let A:=fun i=>normalizedVolume (K i\B)
  let N:=fun i=>normalizedVolume (B\K i)
  let mkP (m:Measure E) : ProbabilityMeasure E :=
    if h:IsProbabilityMeasure m then ⟨m,h⟩ else ⟨Measure.dirac 0,inferInstance⟩
  let μ:=fun i=>mkP (A i)
  let ν:=fun i=>mkP (N i)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBfin : (volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  have hgeom:∀ᶠ i in l,MeasurableSet (K i) ∧ K i⊆closedBall (0:E) 2 ∧
        (volume:Measure E) (K i)=volume B ∧ (volume:Measure E) (K i\B)≠0 ∧
        (∫ x:E,x ∂normalizedVolume (K i))=0 ∧
        (μ i:Measure E)=A i ∧ (ν i:Measure E)=N i := by
    filter_upwards [hAdm,hShell 1 zero_lt_one,hPos] with i ha hs hp
    have hKfin : (volume:Measure E) (K i)≠⊤ := ha.2.2.2.1.trans_ne hBfin
    have hDiffFin : (volume:Measure E) (K i\B)≠⊤ := measure_ne_top_of_subset sdiff_subset hKfin
    have hmiss : (volume:Measure E) (K i\B)≠0 := by
      intro hz
      change 0<(volume:Measure E).real (K i\B)/(volume:Measure E).real B at hp
      simp [Measure.real,hz] at hp
    have hswap : (volume:Measure E) (K i\B)=volume (B\K i) := measure_sdiff_symm
      ha.1.measurableSet.nullMeasurableSet hB.nullMeasurableSet ha.2.2.2.1
      (measure_ne_top_of_subset inter_subset_right hBfin)
    have hA : IsProbabilityMeasure (A i) := normalizedVolume_probability _ hmiss hDiffFin
    have hN : IsProbabilityMeasure (N i) := normalizedVolume_probability _ (hswap ▸ hmiss) (hswap ▸ hDiffFin)
    refine ⟨ha.1.measurableSet,hs.2.trans (closedBall_subset_closedBall (by norm_num)),ha.2.2.2.1,
      hmiss,ha.2.2.2.2,?_,?_⟩
    · simp [μ,mkP,hA]
    · simp [ν,mkP,hN]
  have hAd : ∀ᶠ i in l, IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume B := by
    filter_upwards [hAdm] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
  have hR := actualMixtureRelativeVolumeFullRigidity_iff e he hd K μ ν hgeom lam hlam
  have hS := actualMixtureRelativeVolume_amplitudeEnergy_iff e he hd hL lam hlam K hAdm hShell hPos
  have hd0:0<Module.finrank ℝ E := by omega
  dsimp only at hR ⊢
  constructor
  · intro hactive
    rw [hS]; simp only [geometryMismatch]; rw [hR.1 hactive]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro T
    have hE : (fun i=>(∫ x,T x∂(μ i:Measure E))-(∫ x,T x∂(ν i:Measure E)))=ᶠ[l]
        (fun i=>(∫ x,T x∂A i)-(∫ x,T x∂N i)) := by
      filter_upwards [hgeom] with i hi
      rw [hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]
    exact (tendsto_congr' hE).trans (actualAngularMismatch_test_limit_iff K hd0 hAd hShell hPos T)
  · intro hpure
    rw [hS]; simp only [geometryMismatch]; rw [hR.2 hpure]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro v
    have hE : (fun i=>(∫ x,⟪x,v⟫_ℝ^2∂(μ i:Measure E))-(∫ x,⟪x,v⟫_ℝ^2∂(ν i:Measure E)))=ᶠ[l]
        (fun i=>(∫ x,⟪x,v⟫_ℝ^2∂A i)-(∫ x,⟪x,v⟫_ℝ^2∂N i)) := by
      filter_upwards [hgeom] with i hi
      rw [hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]
    exact (tendsto_congr' hE).trans (actualAngularMismatch_quadratic_limit_iff K hd0 hAd hShell hPos v)

#print axioms actualMixtureRelativeVolume_angularSaturation_iff
end
end PowerDistance
