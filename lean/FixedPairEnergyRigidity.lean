/- SPDX-License-Identifier: MIT -/
import CompactPureEndpointCancellation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem shiftedEffectivePairKernel_continuous {L:ℝ} (t:ShiftParams L × ShiftParams L) :
    Continuous (shiftedEffectivePairKernel (E:=E) t) :=
  shiftedEffectivePairKernel_joint_continuous.comp (continuous_id.prodMk (continuous_const (y:=t)))

theorem shiftedEffectivePairKernel_equalMean_strict_either
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne:μ≠ν) (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    (hm:∀ z:E,(∫ x,⟪x,z⟫_ℝ∂μ)=(∫ x,⟪x,z⟫_ℝ∂ν))
    {L:ℝ} (t:ShiftParams L×ShiftParams L)
    (hactive:t.1.val.2<2 ∨ t.2.val.2<2) :
    0<pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) := by
  rcases hactive with h | h
  · exact shiftedEffectivePairKernel_equalMean_strict e he hd μ ν hne hμ hν hm t h
  · have hG' := bounded_shiftedObservable_strict E μ ν hne t.2.property.1
      (show 0<t.2.val.2 by have := t.2.property.2.2.1; linarith) h hμ hν
    have hG : pairObservableEnergy μ ν (shiftFamily t.2)<0 := hG'
    have hF : pairObservableEnergy μ ν (shiftFamily t.1)≤0 :=
      boundedEqualProjectedMean_shiftedObservable_nonpos e he hd μ ν (by norm_num) (by norm_num)
        t.1.property.1 t.1.property.2.2.1 t.1.property.2.2.2 hμ hν hm
    have hH : 0≤pairObservableEnergy μ ν (fun r=>shiftFamily t.1 r*shiftFamily t.2 r) :=
      boundedEqualProjectedMean_shiftedMixed_nonneg e he hd μ ν (by norm_num) (by norm_num)
        t.1.property.1 t.2.property.1 t.1.property.2.2.1 t.1.property.2.2.2
        t.2.property.2.2.1 t.2.property.2.2.2 hμ hν hm
    rw [shiftedEffectivePairKernel_energy_eq_general μ ν hμ hν t]
    unfold covarianceEnergyCorrection
    linarith only [hH,mul_neg_of_pos_of_neg (shiftedBallFamilyMean_pos (E:=E) (by omega) t.1) hG,
      mul_nonpos_of_nonneg_of_nonpos (shiftedBallFamilyMean_pos (E:=E) (by omega) t.2).le hF]

theorem shiftedEffectivePairKernel_pureTwo_energy
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E∂μ,‖x‖≤2) (hν:∀ᵐ x:E∂ν,‖x‖≤2)
    (hm:∀ z:E,(∫ x,⟪x,z⟫_ℝ∂μ)=(∫ x,⟪x,z⟫_ℝ∂ν))
    {L:ℝ} (t:ShiftParams L×ShiftParams L) (h1:t.1.val.2=2) (h2:t.2.val.2=2) :
    pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) =
      pairObservableEnergy μ ν (fun d:ℝ=>d^4) := by
  have hμM := boundedLaw_projection_fourthMoments μ (by norm_num:0≤(2:ℝ)) hμ
  have hνM := boundedLaw_projection_fourthMoments ν (by norm_num:0≤(2:ℝ)) hν
  have h2r := ambientPowerEnergy_two_zero E μ ν e he hd
    (boundedLaws_pairPower_integrable μ μ (by norm_num) (by norm_num) (by norm_num : (0:ℝ)≤2) hμ hμ)
    (boundedLaws_pairPower_integrable ν ν (by norm_num) (by norm_num) (by norm_num : (0:ℝ)≤2) hν hν)
    (boundedLaws_pairPower_integrable μ ν (by norm_num) (by norm_num) (by norm_num : (0:ℝ)≤2) hμ hν)
    (fun z=>(hμM z).1) (fun z=>(hνM z).1) (fun z=>(hμM z).2.1) (fun z=>(hνM z).2.1) hm
  have hz : pairObservableEnergy μ ν (fun d:ℝ=>d^2)=0 := by
    change signedKernelEnergy μ ν (fun z:E×E=>dist z.1 z.2^2)=0
    simpa only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] using h2r
  have hF (s:ShiftParams L) (ht:s.val.2=2) : shiftFamily s = fun d:ℝ=>d^2 := by
    funext d
    unfold shiftFamily shiftedBallObservable
    rw [ht,show (2:ℝ)/2=1 by norm_num,Real.rpow_one,Real.rpow_one]
    ring
  rw [shiftedEffectivePairKernel_energy_eq_general μ ν hμ hν t,hF t.1 h1,hF t.2 h2,hz]
  unfold covarianceEnergyCorrection
  simp only [mul_zero,sub_zero]
  congr 1
  funext d
  ring

/-- Complete active fixed-pair energy criterion for arbitrary filters:
no weak limit is assumed and either exponent may be strictly below two. -/
theorem shiftedPair_full_weak_saturation_active_iff {ι:Type*} {l:Filter ι}
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:ι→ProbabilityMeasure E)
    (hμ:∀ᶠ i in l,∀ᵐ x∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l,∀ᵐ x∂(ν i:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l,∀ v:E,(∫ x,⟪x,v⟫_ℝ∂(μ i:Measure E))=(∫ x,⟪x,v⟫_ℝ∂(ν i:Measure E)))
    {L:ℝ} (t:ShiftParams L×ShiftParams L) (hactive:t.1.val.2<2 ∨ t.2.val.2<2) :
    Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedEffectivePairKernel (E:=E) t)) l (𝓝 0) ↔
    ∀ J:BoundedContinuousFunction E ℝ,Tendsto (fun i=>(∫ x,J x∂(μ i:Measure E))-(∫ x,J x∂(ν i:Measure E))) l (𝓝 0) := by
  let J:=shiftedEffectivePairKernel (E:=E) t
  have hJ:Continuous J := shiftedEffectivePairKernel_continuous t
  constructor
  · intro hzero T
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
    obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
    have hmean₀ := weak_equal_projected_means μ ν μ₀ ν₀ hm hn (by norm_num)
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀ (hmean.filter_mono hu)
    have hlim := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num) J hJ
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
    have hz := tendsto_nhds_unique hlim (hzero.mono_left hu)
    have heq : μ₀=ν₀ := by
      by_contra hne
      have hne' : (μ₀:Measure E)≠(ν₀:Measure E) := fun h=>hne (Subtype.ext h)
      exact (ne_of_gt (shiftedEffectivePairKernel_equalMean_strict_either e he hd
        (μ₀:Measure E) (ν₀:Measure E) hne' hμ₀ hν₀ hmean₀ t hactive)) hz
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm T
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn T
    rw [heq] at h1
    simpa only [sub_self] using h1.sub h2
  · intro hcancel
    exact full_weak_cancellation_energy_zero μ ν hμ hν hcancel J hJ

/-- Pure fixed-pair energy retains exactly the directional second moments,
not full weak equality. No weak limit is supplied. -/
theorem shiftedPair_full_weak_saturation_pureTwo_iff {ι:Type*} {l:Filter ι}
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν:ι→ProbabilityMeasure E)
    (hμ:∀ᶠ i in l,∀ᵐ x∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l,∀ᵐ x∂(ν i:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l,∀ v:E,(∫ x,⟪x,v⟫_ℝ∂(μ i:Measure E))=(∫ x,⟪x,v⟫_ℝ∂(ν i:Measure E)))
    {L:ℝ} (t:ShiftParams L×ShiftParams L) (ht1:t.1.val.2=2) (ht2:t.2.val.2=2) :
    Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedEffectivePairKernel (E:=E) t)) l (𝓝 0) ↔
    ∀ v:E,Tendsto (fun i=>(∫ x,⟪x,v⟫_ℝ^2∂(μ i:Measure E))-(∫ x,⟪x,v⟫_ℝ^2∂(ν i:Measure E))) l (𝓝 0) := by
  let J:=shiftedEffectivePairKernel (E:=E) t
  have hJ:Continuous J := shiftedEffectivePairKernel_continuous t
  constructor
  · intro hzero v
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
    obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
    have hmean₀ := weak_equal_projected_means μ ν μ₀ ν₀ hm hn (by norm_num)
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀ (hmean.filter_mono hu)
    have hlim := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num) J hJ
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
    have hz := tendsto_nhds_unique hlim (hzero.mono_left hu)
    change pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) (shiftedEffectivePairKernel (E:=E) t)=0 at hz
    rw [shiftedEffectivePairKernel_pureTwo_energy e he hd _ _ hμ₀ hν₀ hmean₀ t ht1 ht2] at hz
    change signedKernelEnergy (μ₀:Measure E) (ν₀:Measure E) (fun z:E×E=>dist z.1 z.2^(4:ℕ))=0 at hz
    have h4 : signedKernelEnergy (μ₀:Measure E) (ν₀:Measure E) (fun z:E×E=>dist z.1 z.2^(4:ℝ))=0 := by
      rw [show (4:ℝ)=(4:ℕ) by norm_num]
      simpa only [Real.rpow_natCast] using hz
    have heq := (bounded_quarticEnergy_zero_iff_projected_secondMoment (μ₀:Measure E) (ν₀:Measure E)
      e he hd (by norm_num) (by norm_num) hμ₀ hν₀ hmean₀).mp h4 v
    have h1 := projectedSecondMean_weak_tendsto μ μ₀ hm (by norm_num) (hμ.filter_mono hu) hμ₀ v
    have h2 := projectedSecondMean_weak_tendsto ν ν₀ hn (by norm_num) (hν.filter_mono hu) hν₀ v
    rw [heq] at h1
    simpa only [sub_self] using h1.sub h2
  · intro hs
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨μ₀,hμ₀,hm⟩ := boundedProbability_ultrafilter_limit u μ (hμ.filter_mono hu)
    obtain ⟨ν₀,hν₀,hn⟩ := boundedProbability_ultrafilter_limit u ν (hν.filter_mono hu)
    have heq (v:E) : (∫ x,⟪x,v⟫_ℝ^2∂(μ₀:Measure E))=(∫ x,⟪x,v⟫_ℝ^2∂(ν₀:Measure E)) := by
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
    have hlim := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num) J hJ
      (hμ.filter_mono hu) (hν.filter_mono hu) hμ₀ hν₀
    change Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E) (shiftedEffectivePairKernel (E:=E) t))
      u (𝓝 (pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) (shiftedEffectivePairKernel (E:=E) t))) at hlim
    rwa [shiftedEffectivePairKernel_pureTwo_energy e he hd _ _ hμ₀ hν₀ hmean₀ t ht1 ht2,h4'] at hlim

#print axioms shiftedEffectivePairKernel_continuous
#print axioms shiftedEffectivePairKernel_equalMean_strict_either
#print axioms shiftedEffectivePairKernel_pureTwo_energy
#print axioms shiftedPair_full_weak_saturation_active_iff
#print axioms shiftedPair_full_weak_saturation_pureTwo_iff
end
end PowerDistance
