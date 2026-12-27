/- SPDX-License-Identifier: MIT -/
import CompactProbabilityWeakCancellation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem clippedProjection_square_integral_eq (v:E) (R:ℝ) (hR:0≤R)
    (μ:ProbabilityMeasure E) (hμ:∀ᵐ x ∂(μ:Measure E),‖x‖≤R) :
    (∫ x,(clippedProjection v R hR x)^2 ∂(μ:Measure E)) =
      ∫ x,⟪x,v⟫_ℝ^2 ∂(μ:Measure E) := by
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  have h := (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  change (min (max ⟪x,v⟫_ℝ (-(R*‖v‖))) (R*‖v‖))^2=_
  rw [max_eq_left hlo,min_eq_left hhi]

omit [FiniteDimensional ℝ E] in
theorem projectedSecondMean_weak_tendsto {ι : Type*} {l : Filter ι}
    (μ : ι→ProbabilityMeasure E) (μ₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) {R:ℝ} (hR:0≤R)
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤R)
    (hμ₀ : ∀ᵐ x ∂(μ₀:Measure E),‖x‖≤R)
    (v:E) :
    Tendsto (fun i=>∫ x,⟪x,v⟫_ℝ^2 ∂(μ i:Measure E)) l
      (𝓝 (∫ x,⟪x,v⟫_ℝ^2 ∂(μ₀:Measure E))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm ((clippedProjection v R hR)^2)
  change Tendsto (fun i=>∫ x,(clippedProjection v R hR x)^2 ∂(μ i:Measure E))
    l (𝓝 (∫ x,(clippedProjection v R hR x)^2 ∂(μ₀:Measure E))) at h
  rw [clippedProjection_square_integral_eq v R hR μ₀ hμ₀] at h
  apply h.congr'
  filter_upwards [hμ] with i hi
  exact clippedProjection_square_integral_eq v R hR (μ i) hi

/-- Full-filter pure squared-distance endpoint saturation forces convergence
of the differences of all projected second moments, and conversely. -/
theorem shiftedMixture_full_weak_saturation_pureTwo_iff {ι:Type*} {l:Filter ι}
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:ι→ProbabilityMeasure E)
    (hμ:∀ᶠ i in l,∀ᵐ x ∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l,∀ᵐ x ∂(ν i:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l,∀ v:E,(∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E))=
      (∫ x,⟪x,v⟫_ℝ ∂(ν i:Measure E)))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    (hTwo:∀ᵐ t ∂lam,t.val.2=2) :
    Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedMixtureEffectiveKernel (E:=E) lam)) l (𝓝 0) ↔
    ∀ v:E, Tendsto (fun i=>(∫ x,⟪x,v⟫_ℝ^2 ∂(μ i:Measure E))-
      (∫ x,⟪x,v⟫_ℝ^2 ∂(ν i:Measure E))) l (𝓝 0) := by
  constructor
  · intro hz v
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
    obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
    have heq := shiftedMixture_weak_saturation_pureTwo e he hd μ ν μ₀ ν₀ hm hn
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀ (hmean.filter_mono hu)
      lam hlam hTwo (hz.mono_left hu) v
    have h1 := projectedSecondMean_weak_tendsto μ μ₀ hm (by norm_num) (hμ.filter_mono hu) hμ₀ v
    have h2 := projectedSecondMean_weak_tendsto ν ν₀ hn (by norm_num) (hν.filter_mono hu) hν₀ v
    rw [heq] at h1
    simpa only [sub_self] using h1.sub h2
  · intro hs
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
    obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
    have heq (v:E) : (∫ x,⟪x,v⟫_ℝ^2 ∂(μ₀:Measure E))=(∫ x,⟪x,v⟫_ℝ^2 ∂(ν₀:Measure E)) := by
      have h1 := projectedSecondMean_weak_tendsto μ μ₀ hm (by norm_num) (hμ.filter_mono hu) hμ₀ v
      have h2 := projectedSecondMean_weak_tendsto ν ν₀ hn (by norm_num) (hν.filter_mono hu) hν₀ v
      exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub h2) ((hs v).mono_left hu))
    have hmean₀ := weak_equal_projected_means μ ν μ₀ ν₀ hm hn (by norm_num)
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀ (hmean.filter_mono hu)
    have h4 := (bounded_quarticEnergy_zero_iff_projected_secondMoment (μ₀:Measure E) (ν₀:Measure E)
      e he hd (by norm_num) (by norm_num) hμ₀ hν₀ hmean₀).mpr heq
    have h4' : pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) (fun d:ℝ=>d^4)=0 := by
      change signedKernelEnergy (μ₀:Measure E) (ν₀:Measure E) (fun z:E×E=>dist z.1 z.2^(4:ℕ))=0
      simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using h4
    have hlim := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num)
      (shiftedMixtureEffectiveKernel (E:=E) lam) (shiftedMixtureEffectiveKernel_continuous lam)
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
    rw [shiftedMixtureEffectiveKernel_pureTwo_energy e he hd _ _ hμ₀ hν₀ hmean₀ lam hTwo,h4',mul_zero] at hlim
    exact hlim

#print axioms clippedProjection_square_integral_eq
#print axioms projectedSecondMean_weak_tendsto
#print axioms shiftedMixture_full_weak_saturation_pureTwo_iff
end
end PowerDistance
