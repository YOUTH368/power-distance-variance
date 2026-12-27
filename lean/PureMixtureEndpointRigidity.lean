/- SPDX-License-Identifier: MIT -/
import MixtureWeakSaturation
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem shiftedMixtureEffectiveKernel_pureTwo_energy
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    (hm:∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ)=(∫ x:E, ⟪x,z⟫_ℝ ∂ν))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hTwo:∀ᵐ t ∂lam,t.val.2=2) :
    pairObservableEnergy μ ν (shiftedMixtureEffectiveKernel (E:=E) lam) =
      (lam.real Set.univ)^2*pairObservableEnergy μ ν (fun d:ℝ=>d^4) := by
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
  have hF (t:ShiftParams L) (ht:t.val.2=2) : shiftFamily t = fun d:ℝ=>d^2 := by
    funext d
    unfold shiftFamily shiftedBallObservable
    rw [ht,show (2:ℝ)/2=1 by norm_num,Real.rpow_one,Real.rpow_one]
    ring
  obtain ⟨_,heq⟩ := shiftedMixtureEffectiveKernel_energy_integral μ ν hμ hν lam
  rw [heq]
  have hAE : ∀ᵐ t:ShiftParams L × ShiftParams L ∂lam.prod lam,
      pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) =
        pairObservableEnergy μ ν (fun d:ℝ=>d^4) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=lam) (ν:=lam)).tendsto_ae.eventually hTwo,
      (Measure.quasiMeasurePreserving_snd (μ:=lam) (ν:=lam)).tendsto_ae.eventually hTwo] with t ht ht'
    rw [shiftedEffectivePairKernel_energy_eq_general μ ν hμ hν t,hF t.1 ht,hF t.2 ht',hz]
    unfold covarianceEnergyCorrection
    simp only [mul_zero,sub_zero]
    congr 1
    funext d
    ring
  rw [integral_congr_ae hAE,integral_const,smul_eq_mul,←univ_prod_univ,measureReal_prod_prod,pow_two]

/-- Pure endpoint mixture weak saturation retains exactly projected
second-moment equality, not equality of probability measures. -/
theorem shiftedMixture_weak_saturation_pureTwo {ι : Type*} {l : Filter ι} [l.NeBot]
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : ι→ProbabilityMeasure E) (μ₀ ν₀ : ProbabilityMeasure E)
    (hm : Tendsto μ l (𝓝 μ₀)) (hn : Tendsto ν l (𝓝 ν₀))
    (hμ:∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure E),‖x‖≤2)
    (hν:∀ᶠ i in l, ∀ᵐ x ∂(ν i:Measure E),‖x‖≤2)
    (hμ₀:∀ᵐ x ∂(μ₀:Measure E),‖x‖≤2)
    (hν₀:∀ᵐ x ∂(ν₀:Measure E),‖x‖≤2)
    (hmean:∀ᶠ i in l, ∀ v:E, (∫ x,⟪x,v⟫_ℝ ∂(μ i:Measure E)) =
      (∫ x,⟪x,v⟫_ℝ ∂(ν i:Measure E)))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    (hTwo:∀ᵐ t ∂lam,t.val.2=2)
    (hzero : Tendsto (fun i=>pairObservableEnergy (μ i:Measure E) (ν i:Measure E)
      (shiftedMixtureEffectiveKernel (E:=E) lam)) l (𝓝 0)) :
    ∀ v:E, (∫ x:E,⟪x,v⟫_ℝ^2 ∂(μ₀:Measure E)) =
      (∫ x:E,⟪x,v⟫_ℝ^2 ∂(ν₀:Measure E)) := by
  have hmean₀ := weak_equal_projected_means μ ν μ₀ ν₀ hm hn (by norm_num) hμ hν hμ₀ hν₀ hmean
  have h := pairObservableEnergy_weak_tendsto μ ν μ₀ ν₀ hm hn (by norm_num)
    (shiftedMixtureEffectiveKernel (E:=E) lam) (shiftedMixtureEffectiveKernel_continuous lam)
    hμ hν hμ₀ hν₀
  have hz := tendsto_nhds_unique h hzero
  rw [shiftedMixtureEffectiveKernel_pureTwo_energy e he hd _ _ hμ₀ hν₀ hmean₀ lam hTwo] at hz
  have hm0 : 0<lam.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hlam) (measure_ne_top _ _)
  have h4 : pairObservableEnergy (μ₀:Measure E) (ν₀:Measure E) (fun d:ℝ=>d^4)=0 :=
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hm0.ne')
  change signedKernelEnergy (μ₀:Measure E) (ν₀:Measure E) (fun z:E×E=>dist z.1 z.2^(4:ℕ))=0 at h4
  have h4' : signedKernelEnergy (μ₀:Measure E) (ν₀:Measure E) (fun z:E×E=>dist z.1 z.2^(4:ℝ))=0 := by
    rw [show (4:ℝ)=(4:ℕ) by norm_num]
    simpa only [Real.rpow_natCast] using h4
  exact (bounded_quarticEnergy_zero_iff_projected_secondMoment (μ₀:Measure E) (ν₀:Measure E)
    e he hd (by norm_num) (by norm_num) hμ₀ hν₀ hmean₀).mp h4'

#print axioms shiftedMixtureEffectiveKernel_pureTwo_energy
#print axioms shiftedMixture_weak_saturation_pureTwo
end
end PowerDistance
