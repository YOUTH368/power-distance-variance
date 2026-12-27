/- SPDX-License-Identifier: MIT -/
import EqualMeanShiftedSigns
import WeakShiftedEnergy
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Set Filter Real ConvexDistancePolar Metric
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Effective clipped kernel signed energy, with actual compact-parameter
Fubini for arbitrary bounded probability laws. -/
theorem shiftedMixtureEffectiveKernel_energy_integral (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    Integrable (fun t : ShiftParams L × ShiftParams L =>
      pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t)) (lam.prod lam) ∧
    pairObservableEnergy μ ν (shiftedMixtureEffectiveKernel (E:=E) lam) =
      ∫ t, pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) ∂(lam.prod lam) := by
  let P := shiftedMixtureEffectiveKernel (E:=E) lam
  let A := fun t : ShiftParams L × ShiftParams L => pairObservableCross μ μ (shiftedEffectivePairKernel (E:=E) t)
  let B := fun t : ShiftParams L × ShiftParams L => pairObservableCross ν ν (shiftedEffectivePairKernel (E:=E) t)
  let C := fun t : ShiftParams L × ShiftParams L => pairObservableCross μ ν (shiftedEffectivePairKernel (E:=E) t)
  let κ := lam.prod lam
  obtain ⟨hA,ha⟩ := shiftedMixtureEffectiveKernel_cross μ μ hμ hμ lam
  obtain ⟨hB,hb⟩ := shiftedMixtureEffectiveKernel_cross ν ν hν hν lam
  obtain ⟨hC,hc⟩ := shiftedMixtureEffectiveKernel_cross μ ν hμ hν lam
  refine ⟨(hA.add hB).sub (hC.const_mul 2),?_⟩
  change pairObservableCross μ μ P+pairObservableCross ν ν P-2*pairObservableCross μ ν P =
    ∫ t, A t+B t-2*C t ∂κ
  rw [ha,hb,hc]
  symm
  calc
    _ = (∫ t,A t+B t ∂κ)-(∫ t,2*C t ∂κ) := integral_sub (hA.add hB) (hC.const_mul _)
    _ = ((∫ t,A t ∂κ)+(∫ t,B t ∂κ))-(∫ t,2*C t ∂κ) := by
      congr 1; exact integral_add hA hB
    _ = _ := by rw [integral_const_mul]

theorem shiftedEffectivePairKernel_energy_eq_general (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    {L:ℝ} (t:ShiftParams L × ShiftParams L) :
    pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) =
      covarianceEnergyCorrection (shiftedBallFamilyMean (E:=E) t.1) (shiftedBallFamilyMean (E:=E) t.2)
        (pairObservableEnergy μ ν (shiftFamily t.1)) (pairObservableEnergy μ ν (shiftFamily t.2))
        (pairObservableEnergy μ ν (fun r=>shiftFamily t.1 r*shiftFamily t.2 r)) := by
  let F := shiftFamily t.1
  let H := shiftFamily t.2
  let M := shiftedBallFamilyMean (E:=E) t.1
  let N := shiftedBallFamilyMean (E:=E) t.2
  let P := shiftedEffectivePairKernel (E:=E) t
  have ha := shiftedEffectivePairKernel_cross_eq μ μ hμ hμ t
  have hb := shiftedEffectivePairKernel_cross_eq ν ν hν hν t
  have hc := shiftedEffectivePairKernel_cross_eq μ ν hμ hν t
  change pairObservableCross μ μ P = pairObservableCross μ μ (fun r=>F r*H r) -
    N*pairObservableCross μ μ F - M*pairObservableCross μ μ H at ha
  change pairObservableCross ν ν P = pairObservableCross ν ν (fun r=>F r*H r) -
    N*pairObservableCross ν ν F - M*pairObservableCross ν ν H at hb
  change pairObservableCross μ ν P = pairObservableCross μ ν (fun r=>F r*H r) -
    N*pairObservableCross μ ν F - M*pairObservableCross μ ν H at hc
  change pairObservableCross μ μ P+pairObservableCross ν ν P-2*pairObservableCross μ ν P =
    (pairObservableCross μ μ (fun r=>F r*H r)+pairObservableCross ν ν (fun r=>F r*H r)-2*pairObservableCross μ ν (fun r=>F r*H r))-
      N*(pairObservableCross μ μ F+pairObservableCross ν ν F-2*pairObservableCross μ ν F)-
      M*(pairObservableCross μ μ H+pairObservableCross ν ν H-2*pairObservableCross μ ν H)
  rw [ha,hb,hc]
  ring

theorem shiftedEffectivePairKernel_equalMean_nonneg
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    (hm:∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ)=(∫ x:E, ⟪x,z⟫_ℝ ∂ν))
    {L:ℝ} (t:ShiftParams L × ShiftParams L) :
    0≤pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) := by
  have hF := boundedEqualProjectedMean_shiftedObservable_nonpos e he hd μ ν (by norm_num) (by norm_num)
    t.1.property.1 t.1.property.2.2.1 t.1.property.2.2.2 hμ hν hm
  have hG := boundedEqualProjectedMean_shiftedObservable_nonpos e he hd μ ν (by norm_num) (by norm_num)
    t.2.property.1 t.2.property.2.2.1 t.2.property.2.2.2 hμ hν hm
  have hH := boundedEqualProjectedMean_shiftedMixed_nonneg e he hd μ ν (by norm_num) (by norm_num)
    t.1.property.1 t.2.property.1 t.1.property.2.2.1 t.1.property.2.2.2
    t.2.property.2.2.1 t.2.property.2.2.2 hμ hν hm
  rw [shiftedEffectivePairKernel_energy_eq_general μ ν hμ hν t]
  exact covarianceEnergyCorrection_nonneg (shiftedBallFamilyMean_pos (E:=E) (by omega) t.1).le
    (shiftedBallFamilyMean_pos (E:=E) (by omega) t.2).le hF hG hH

theorem shiftedEffectivePairKernel_equalMean_strict
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hne:μ≠ν)
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    (hm:∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ)=(∫ x:E, ⟪x,z⟫_ℝ ∂ν))
    {L:ℝ} (t:ShiftParams L × ShiftParams L) (hactive:t.1.val.2<2) :
    0<pairObservableEnergy μ ν (shiftedEffectivePairKernel (E:=E) t) := by
  have hF' := bounded_shiftedObservable_strict E μ ν hne t.1.property.1
    (show 0<t.1.val.2 by have := t.1.property.2.2.1; linarith) hactive hμ hν
  have hF : pairObservableEnergy μ ν (shiftFamily t.1)<0 := hF'
  have hG : pairObservableEnergy μ ν (shiftFamily t.2)≤0 :=
    boundedEqualProjectedMean_shiftedObservable_nonpos e he hd μ ν (by norm_num) (by norm_num)
      t.2.property.1 t.2.property.2.2.1 t.2.property.2.2.2 hμ hν hm
  have hH : 0≤pairObservableEnergy μ ν (fun r=>shiftFamily t.1 r*shiftFamily t.2 r) :=
    boundedEqualProjectedMean_shiftedMixed_nonneg e he hd μ ν (by norm_num) (by norm_num)
      t.1.property.1 t.2.property.1 t.1.property.2.2.1 t.1.property.2.2.2
      t.2.property.2.2.1 t.2.property.2.2.2 hμ hν hm
  rw [shiftedEffectivePairKernel_energy_eq_general μ ν hμ hν t]
  unfold covarianceEnergyCorrection
  linarith only [hH,mul_neg_of_pos_of_neg (shiftedBallFamilyMean_pos (E:=E) (by omega) t.2) hF,
    mul_nonpos_of_nonneg_of_nonpos (shiftedBallFamilyMean_pos (E:=E) (by omega) t.1).le hG]

/-- Effective mixed kernel is strictly positive on unequal probability
laws with equal projected means if the mixture assigns positive mass
to exponents strictly less than two. -/
theorem shiftedMixtureEffectiveKernel_equalMean_strict
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hne:μ≠ν)
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    (hm:∀ z:E, (∫ x:E, ⟪x,z⟫_ℝ ∂μ)=(∫ x:E, ⟪x,z⟫_ℝ ∂ν))
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam]
    (hactive:0<lam {t:ShiftParams L | t.val.2<2}) :
    0<pairObservableEnergy μ ν (shiftedMixtureEffectiveKernel (E:=E) lam) := by
  obtain ⟨hi,heq⟩ := shiftedMixtureEffectiveKernel_energy_integral μ ν hμ hν lam
  rw [heq,integral_pos_iff_support_of_nonneg
    (shiftedEffectivePairKernel_equalMean_nonneg e he hd μ ν hμ hν hm) hi]
  have hmass : 0<lam Set.univ := hactive.trans_le (measure_mono (subset_univ _))
  have hprod : 0<(lam.prod lam) ({t:ShiftParams L | t.val.2<2} ×ˢ Set.univ) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hactive.ne' hmass.ne'
  apply hprod.trans_le
  apply measure_mono
  intro t ht
  exact (shiftedEffectivePairKernel_equalMean_strict e he hd μ ν hne hμ hν hm t ht.1).ne'

#print axioms shiftedMixtureEffectiveKernel_energy_integral
#print axioms shiftedEffectivePairKernel_energy_eq_general
#print axioms shiftedEffectivePairKernel_equalMean_nonneg
#print axioms shiftedEffectivePairKernel_equalMean_strict
#print axioms shiftedMixtureEffectiveKernel_equalMean_strict
end
end PowerDistance
