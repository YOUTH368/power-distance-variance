/- SPDX-License-Identifier: MIT -/
import CompactPureEndpointCancellation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem shiftParams_active_or_pure {L:ℝ} (lam:Measure (ShiftParams L)) :
    0<lam {t:ShiftParams L | t.val.2<2} ∨ (∀ᵐ t ∂lam,t.val.2=2) := by
  rcases eq_zero_or_pos (lam {t:ShiftParams L | t.val.2<2}) with hz | hp
  · right
    rw [ae_iff]
    have he : {t:ShiftParams L | t.val.2≠2} = {t:ShiftParams L | t.val.2<2} := by
      ext t
      change (t.val.2≠2) ↔ (t.val.2<2)
      exact ⟨fun h=>lt_of_le_of_ne t.property.2.2.2 h,ne_of_lt⟩
    rwa [he]
  · exact Or.inl hp

/-- Full-filter actual relative-volume rigidity with both converses. No
weak limits or subsequences are supplied: compactness handles them.
The active exponent case and the pure squared-distance endpoint have
different exact cancellation criteria. -/
theorem actualMixtureRelativeVolumeFullRigidity_iff {ι : Type*} {l : Filter ι}
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (K:ι→Set E) (μ ν:ι→ProbabilityMeasure E)
    (hgeom:
      let B:=closedBall (0:E) 1
      ∀ᶠ i in l, MeasurableSet (K i) ∧ K i⊆closedBall (0:E) 2 ∧
        (volume:Measure E) (K i)=volume B ∧ (volume:Measure E) (K i\B)≠0 ∧
        (∫ x:E,x ∂normalizedVolume (K i))=0 ∧
        (μ i:Measure E)=normalizedVolume (K i\B) ∧
        (ν i:Measure E)=normalizedVolume (B\K i))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0) :
    let B:=closedBall (0:E) 1
    let δ:=fun i=>(volume:Measure E).real (K i\B)/(volume:Measure E).real B
    let Sat := Tendsto (fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam / (δ i)^2) l (𝓝 0)
    (0<lam {t:ShiftParams L | t.val.2<2} →
      (Sat ↔ ∀ J:BoundedContinuousFunction E ℝ, Tendsto (fun i=>
        (∫ x,J x ∂(μ i:Measure E))-(∫ x,J x ∂(ν i:Measure E))) l (𝓝 0))) ∧
    ((∀ᵐ t ∂lam,t.val.2=2) →
      (Sat ↔ ∀ v:E, Tendsto (fun i=>
        (∫ x,⟪x,v⟫_ℝ^2 ∂(μ i:Measure E))-(∫ x,⟪x,v⟫_ℝ^2 ∂(ν i:Measure E))) l (𝓝 0))) := by
  let B:=closedBall (0:E) 1
  let δ:=fun i=>(volume:Measure E).real (K i\B)/(volume:Measure E).real B
  let J:=shiftedMixtureEffectiveKernel (E:=E) lam
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBsub : B⊆closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  have hB0 : (volume:Measure E) B≠0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
  have hBfin : (volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  have hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤2 := by
    filter_upwards [hgeom] with i hi
    rcases hi with ⟨hiK,hisub,hiv,himiss,hicent,hiμ,hiν⟩
    rw [hiμ]
    exact normalizedVolume_norm_bound_of_subset (K i\B) (hiK.diff hB) (sdiff_subset.trans hisub)
  have hν : ∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E),‖x‖≤2 := by
    filter_upwards [hgeom] with i hi
    rcases hi with ⟨hiK,hisub,hiv,himiss,hicent,hiμ,hiν⟩
    rw [hiν]
    exact normalizedVolume_norm_bound_of_subset (B\K i) (hB.diff hiK) (sdiff_subset.trans hBsub)
  have hmean : ∀ᶠ i in l, ∀ v:E,
      (∫ x:E,⟪x,v⟫_ℝ ∂(μ i:Measure E))=(∫ x:E,⟪x,v⟫_ℝ ∂(ν i:Measure E)) := by
    filter_upwards [hgeom] with i hi v
    rcases hi with ⟨hiK,hisub,hiv,himiss,hicent,hiμ,hiν⟩
    rw [hiμ,hiν]
    exact actualUnitBallMismatch_projectedMean_equal (K i) hiK hisub hiv himiss hicent v
  have heqEvent : (fun i=>shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(δ i)^2)
      =ᶠ[l] (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) J) := by
    filter_upwards [hgeom] with i hi
    rcases hi with ⟨hiK,hisub,hiv,himiss,hicent,hiμ,hiν⟩
    have hK0 : (volume:Measure E) (K i)≠0 := hiv.trans_ne hB0
    have hKfin : (volume:Measure E) (K i)≠⊤ := hiv.trans_ne hBfin
    let _ : IsProbabilityMeasure (normalizedVolume (K i)) := normalizedVolume_probability _ hK0 hKfin
    have hα : ∀ᵐ x ∂normalizedVolume (K i),‖x‖≤2 :=
      normalizedVolume_norm_bound_of_subset _ hiK hisub
    have hδ0 : 0<δ i := div_pos (ENNReal.toReal_pos himiss (measure_ne_top_of_subset sdiff_subset hKfin))
      (ENNReal.toReal_pos hB0 hBfin)
    have heq := actualUnitBallMismatchEnergy_exact J (shiftedMixtureEffectiveKernel_continuous lam) (K i)
      hiK hisub hiv himiss
    change pairObservableEnergy (normalizedVolume (K i)) (unitBallProb:Measure E) J =
      (δ i)^2*pairObservableEnergy (normalizedVolume (K i\B)) (normalizedVolume (B\K i)) J at heq
    change shiftedMixtureEnergyCorrection (normalizedVolume (K i)) lam/(δ i)^2=_
    rw [shiftedMixtureEnergyCorrection_eq_effective _ hα lam]
    change pairObservableEnergy (normalizedVolume (K i)) (unitBallProb:Measure E) J/(δ i)^2=_
    rw [heq,hiμ,hiν]
    field_simp [hδ0.ne']
    rfl
  have heqT := tendsto_congr' (l₂:=𝓝 (0:ℝ)) heqEvent
  dsimp only
  change (0<lam {t:ShiftParams L | t.val.2<2} → (_ ↔ _)) ∧ _
  constructor
  · intro hactive
    constructor
    · intro hzero T
      exact shiftedMixture_full_weak_saturation_active e he hd μ ν hμ hν hmean lam hactive (heqT.mp hzero) T
    · intro hcancel
      exact heqT.mpr (full_weak_cancellation_energy_zero μ ν hμ hν hcancel J (shiftedMixtureEffectiveKernel_continuous lam))
  · intro hTwo
    exact heqT.trans (shiftedMixture_full_weak_saturation_pureTwo_iff e he hd μ ν hμ hν hmean lam hlam hTwo)

#print axioms shiftParams_active_or_pure
#print axioms actualMixtureRelativeVolumeFullRigidity_iff
end
end PowerDistance
