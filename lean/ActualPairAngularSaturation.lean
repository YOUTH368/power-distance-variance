/- SPDX-License-Identifier: MIT -/
import AngularMismatchPureBridge
import ActualPairAmplitudeEnergyIff
import ActualPairFullRigidity
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar SharpMomentGeometry
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Full actual angular amplitude and cancellation criterion, both ways,
for each shifted covariance pair. -/
theorem actualPairRelativeVolume_angularSaturation_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha0:0≤a) (hb0:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,IsClosed (K i) ∧ 0∈K i ∧ StarConvex ℝ 0 (K i) ∧
      (volume:Measure E) (K i)=volume (closedBall (0:E) 1) ∧
      (∫ x:E,x ∂normalizedVolume (K i))=0)
    (hShell:∀ h>0,∀ᶠ i in l,closedBall (0:E) (1-h)⊆K i ∧ K i⊆closedBall (0:E) (1+h))
    (hPos:∀ᶠ i in l,0<geometryMismatch (K i)) :
    let Sat:=Tendsto (fun i=>shiftedPairCovarianceDeficit (K i) a b s t/(geometryMismatch (K i))^2) l
      (𝓝 (4*shiftedMixedLocalFactor e a b s t/(Module.finrank ℝ E:ℝ)))
    let Amp:=Tendsto (fun i=>∫ u:E,(|unitRadialSignedDefect (K i) u|-1)^2∂(ballDirectionProb:Measure E)) l (𝓝 0)
    (s<1 ∨ t<1 →
      (Sat ↔ Amp ∧ ∀ T:BoundedContinuousFunction E ℝ, Tendsto (fun i=>∫ u,unitRadialSignedDefect (K i) u*T u
        ∂(ballDirectionProb:Measure E)) l (𝓝 0))) ∧
    ((s=1 ∧ t=1) →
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
  let L := max a b
  let u:ShiftParams L:=⟨(a,2*s),ha0,le_max_left _ _,by linarith,by linarith⟩
  let v:ShiftParams L:=⟨(b,2*t),hb0,le_max_right _ _,by linarith,by linarith⟩
  let r:= (u,v)
  have hR := actualPairRelativeVolumeFullRigidity_iff e he hd K μ ν hgeom r
  have hS := actualPairRelativeVolume_amplitudeEnergy_iff e he hd ha0 hb0 hs0 hs1 ht0 ht1 K hAdm hShell hPos
  dsimp only [r,u,v] at hR
  change ((2*s<2 ∨ 2*t<2) → (Tendsto (fun i=>shiftedMixedEnergyCorrection (normalizedVolume (K i)) a b (2*s/2) (2*t/2)/((volume:Measure E).real (K i\B)/(volume:Measure E).real B)^2) l (𝓝 0) ↔ _)) ∧ _ at hR
  simp only [show 2*s/2=s by ring,show 2*t/2=t by ring] at hR
  have hd0:0<Module.finrank ℝ E := by omega
  dsimp only at hR ⊢
  constructor
  · intro hactive
    have hact : 2*s<2 ∨ 2*t<2 := hactive.imp (by intro h;linarith) (by intro h;linarith)
    rw [hS]; simp only [geometryMismatch]; rw [hR.1 hact]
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
    have hpu : 2*s=2 ∧ 2*t=2 := ⟨by linarith [hpure.1],by linarith [hpure.2]⟩
    rw [hS]; simp only [geometryMismatch]; rw [hR.2 hpu]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro v
    have hE : (fun i=>(∫ x,⟪x,v⟫_ℝ^2∂(μ i:Measure E))-(∫ x,⟪x,v⟫_ℝ^2∂(ν i:Measure E)))=ᶠ[l]
        (fun i=>(∫ x,⟪x,v⟫_ℝ^2∂A i)-(∫ x,⟪x,v⟫_ℝ^2∂N i)) := by
      filter_upwards [hgeom] with i hi
      rw [hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]
    exact (tendsto_congr' hE).trans (actualAngularMismatch_quadratic_limit_iff K hd0 hAd hShell hPos v)

#print axioms actualPairRelativeVolume_angularSaturation_iff
end
end PowerDistance
