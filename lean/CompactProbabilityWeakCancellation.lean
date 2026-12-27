/- SPDX-License-Identifier: MIT -/
import ActualMixtureRelativeVolumeWeakRigidity
import Mathlib.MeasureTheory.Measure.Prokhorov
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The space of probability laws supported on the actual compact radius-two
ball is compact in the weak topology (Prokhorov with a constant compact). -/
theorem boundedProbability_isCompact :
    IsCompact {μ : ProbabilityMeasure E | ∀ᵐ x ∂(μ:Measure E),‖x‖≤2} := by
  have hc := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u:=fun _ : ℕ => (0:ℝ≥0)) (K:=fun _ : ℕ=>closedBall (0:E) 2)
    tendsto_const_nhds (fun _=>isCompact_closedBall _ _) (Or.inl inferInstance)
  convert hc using 1
  ext μ
  simp only [Set.mem_ofPred_eq,nonpos_iff_eq_zero,forall_const,ProbabilityMeasure.null_iff_toMeasure_null]
  rw [ae_iff]
  have he : {a:E | ¬‖a‖≤2} = (closedBall (0:E) 2)ᶜ := by
    ext x
    simp [mem_closedBall,dist_zero_right]
  rw [he]

theorem boundedProbability_ultrafilter_limit {ι:Type*} (u:Ultrafilter ι)
    (μ:ι→ProbabilityMeasure E) (hμ:∀ᶠ i in (u:Filter ι),∀ᵐ x ∂(μ i:Measure E),‖x‖≤2) :
    ∃ μ₀:ProbabilityMeasure E, (∀ᵐ x ∂(μ₀:Measure E),‖x‖≤2) ∧ Tendsto μ u (𝓝 μ₀) := by
  let S := {μ : ProbabilityMeasure E | ∀ᵐ x ∂(μ:Measure E),‖x‖≤2}
  have hS : IsCompact S := boundedProbability_isCompact
  have hmem : S ∈ u.map μ := hμ
  obtain ⟨μ₀,hμ₀,hlim⟩ := hS.ultrafilter_le_nhds' (u.map μ) hmem
  exact ⟨μ₀,hμ₀,hlim⟩

/-- Full-filter (hence full-sequence) cancellation for all bounded continuous
test functions. No weakly convergent subsequence or weak limit is supplied. -/
theorem shiftedMixture_full_weak_saturation_active {ι:Type*} {l:Filter ι}
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:ι→ProbabilityMeasure E)
    (hμ:∀ᶠ i in l,∀ᵐ x ∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l,∀ᵐ x ∂(ν i:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l,∀ v:E,(∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E))=
      (∫ x,⟪x,v⟫_ℝ ∂(ν i:Measure E)))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hactive:0<lam {t:ShiftParams L | t.val.2<2})
    (hzero:Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedMixtureEffectiveKernel (E:=E) lam)) l (𝓝 0))
    (J:BoundedContinuousFunction E ℝ) :
    Tendsto (fun i=>(∫ x,J x ∂(μ i:Measure E))-(∫ x,J x ∂(ν i:Measure E))) l (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
  obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
  have heq := shiftedMixture_weak_saturation_active e he hd μ ν μ₀ ν₀ hm hn
    (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
    (hmean.filter_mono hu) lam hactive (hzero.mono_left hu)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm J
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn J
  rw [heq] at h1
  simpa only [sub_self] using h1.sub h2

/-- Conversely, cancellation against all bounded continuous tests forces the
actual signed energy of every continuous radial kernel to tend to zero on
compactly supported pairs of probability laws. No equal-mean premise is needed. -/
theorem full_weak_cancellation_energy_zero {ι:Type*} {l:Filter ι}
    (μ ν:ι→ProbabilityMeasure E)
    (hμ:∀ᶠ i in l,∀ᵐ x ∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l,∀ᵐ x ∂(ν i:Measure E),‖x‖≤2)
    (hcancel:∀ J:BoundedContinuousFunction E ℝ,
      Tendsto (fun i=>(∫ x,J x ∂(μ i:Measure E))-(∫ x,J x ∂(ν i:Measure E))) l (𝓝 0))
    (J:ℝ→ℝ) (hJ:Continuous J) :
    Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) J) l (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
  obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
  have heq : μ₀=ν₀ := by
    apply tendsto_nhds_unique hm
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro K
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm K
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn K
    have hz := tendsto_nhds_unique (h1.sub h2) ((hcancel K).mono_left hu)
    rw [sub_eq_zero.mp hz] at h1
    exact h1
  have he := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num) J hJ
    (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
  have hz : pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) J=0 := by
    rw [heq]
    unfold pairObservableEnergy observableEnergy pairObservableMoment pairObservableCross
    linarith
  rwa [hz] at he

#print axioms boundedProbability_isCompact
#print axioms boundedProbability_ultrafilter_limit
#print axioms shiftedMixture_full_weak_saturation_active
#print axioms full_weak_cancellation_energy_zero
end
end PowerDistance
