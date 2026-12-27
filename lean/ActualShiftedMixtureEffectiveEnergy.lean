/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureEffectiveKernel
set_option warningAsError true
set_option maxHeartbeats 600000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance (L : ℝ) : MetricSpace (ShiftParams L) :=
  inferInstanceAs (MetricSpace {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})
local instance (L : ℝ) : SecondCountableTopology (ShiftParams L) :=
  inferInstanceAs (SecondCountableTopology {t : ℝ×ℝ // 0 ≤ t.1 ∧ t.1 ≤ L ∧ 1 ≤ t.2 ∧ t.2 ≤ 2})

/-- Positive compact parameter measure allows actual Fubini for the
continuous clipped effective kernel. Clipping is exact on all bounded
pair laws in the local shell problem. -/
theorem shiftedMixtureEffectiveKernel_cross (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    Integrable (fun t : ShiftParams L × ShiftParams L =>
      pairObservableCross μ ν (shiftedEffectivePairKernel (E:=E) t)) (lam.prod lam) ∧
    pairObservableCross μ ν (shiftedMixtureEffectiveKernel (E:=E) lam) =
      ∫ t, pairObservableCross μ ν (shiftedEffectivePairKernel (E:=E) t) ∂(lam.prod lam) := by
  let ρ := μ.prod ν
  let κ := lam.prod lam
  let H := fun v : (E×E) × (ShiftParams L × ShiftParams L) =>
    shiftedEffectivePairKernel (E:=E) v.2 (min (max (dist v.1.1 v.1.2) 0) 4)
  have hclip : Continuous (fun v : (E×E) × (ShiftParams L × ShiftParams L) =>
      min (max (dist v.1.1 v.1.2) 0) 4) :=
    ((((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).max continuous_const).min continuous_const)
  have hm : Measurable H := (shiftedEffectivePairKernel_joint_continuous.comp
    (hclip.prodMk continuous_snd)).measurable
  have hH : Integrable H (ρ.prod κ) :=
    bounded_measurable_integrable _ H hm _ (fun v => shiftedEffectivePairKernel_bound v.2
      ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩)
  have hD := bounded_cross_distance_ae_four μ ν hμ hν
  have hf : ∀ᵐ z:E×E ∂ρ, ∀ t : ShiftParams L × ShiftParams L,
      H (z,t)=shiftedEffectivePairKernel (E:=E) t (dist z.1 z.2) := by
    filter_upwards [hD] with z hz t
    simp [H,min_eq_left hz]
  have hEq (t : ShiftParams L × ShiftParams L) :
      (∫ z:E×E, H (z,t) ∂ρ)=pairObservableCross μ ν (shiftedEffectivePairKernel (E:=E) t) :=
    integral_congr_ae (hf.mono fun z hz => hz t)
  refine ⟨hH.integral_prod_right.congr (Eventually.of_forall hEq),?_⟩
  change (∫ z:E×E, ∫ t, H (z,t) ∂κ ∂ρ)=_
  rw [integral_integral_swap hH]
  exact integral_congr_ae (Eventually.of_forall hEq)

theorem shiftedEffectivePairKernel_cross_eq (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2)
    {L:ℝ} (t : ShiftParams L × ShiftParams L) :
    pairObservableCross μ ν (shiftedEffectivePairKernel (E:=E) t) =
      pairObservableCross μ ν (fun r => shiftFamily t.1 r*shiftFamily t.2 r) -
      shiftedBallFamilyMean (E:=E) t.2*pairObservableCross μ ν (shiftFamily t.1) -
      shiftedBallFamilyMean (E:=E) t.1*pairObservableCross μ ν (shiftFamily t.2) := by
  let F := shiftFamily t.1
  let H := shiftFamily t.2
  let M := shiftedBallFamilyMean (E:=E) t.1
  let N := shiftedBallFamilyMean (E:=E) t.2
  let ρ := μ.prod ν
  have hF : Continuous F := shiftedBallObservable_continuous _ (by have := t.1.property.2.2.1; linarith)
  have hH : Continuous H := shiftedBallObservable_continuous _ (by have := t.2.property.2.2.1; linarith)
  have hI₁ := boundedLaws_pairObservable_integrable μ ν hμ hν F hF
  have hI₂ := boundedLaws_pairObservable_integrable μ ν hμ hν H hH
  have hI₃ := boundedLaws_pairObservable_integrable μ ν hμ hν (fun r=>F r*H r) (hF.mul hH)
  let f := fun z : E×E => F (dist z.1 z.2)
  let g := fun z : E×E => H (dist z.1 z.2)
  change (∫ z:E×E, f z*g z-N*f z-M*g z ∂ρ) =
    (∫ z:E×E, f z*g z ∂ρ)-N*(∫ z:E×E, f z ∂ρ)-M*(∫ z:E×E, g z ∂ρ)
  have hIf : Integrable f ρ := hI₁
  have hIg : Integrable g ρ := hI₂
  have hIfg : Integrable (fun z=>f z*g z) ρ := hI₃
  calc
    _ = (∫ z:E×E, f z*g z-N*f z ∂ρ) - (∫ z:E×E, M*g z ∂ρ) :=
      integral_sub (hIfg.sub (hIf.const_mul N)) (hIg.const_mul M)
    _ = ((∫ z:E×E, f z*g z ∂ρ)-(∫ z:E×E, N*f z ∂ρ)) - (∫ z:E×E, M*g z ∂ρ) := by
      congr 1
      exact integral_sub hIfg (hIf.const_mul N)
    _ = _ := by rw [integral_const_mul,integral_const_mul]

theorem shiftedEffectivePairKernel_energy_eq (α:Measure E) [IsProbabilityMeasure α]
    (hα:∀ᵐ x:E ∂α, ‖x‖≤2) {L:ℝ} (t:ShiftParams L × ShiftParams L) :
    pairObservableEnergy α (unitBallProb:Measure E) (shiftedEffectivePairKernel (E:=E) t) =
      shiftedMixedEnergyCorrection α t.1.val.1 t.2.val.1 (t.1.val.2/2) (t.2.val.2/2) := by
  let β : Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤2 := normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1)
    measurableSet_closedBall (closedBall_subset_closedBall (by norm_num))
  let F := shiftFamily t.1
  let H := shiftFamily t.2
  let M := shiftedBallFamilyMean (E:=E) t.1
  let N := shiftedBallFamilyMean (E:=E) t.2
  let P := shiftedEffectivePairKernel (E:=E) t
  have ha := shiftedEffectivePairKernel_cross_eq α α hα hα t
  have hb := shiftedEffectivePairKernel_cross_eq β β hβ hβ t
  have hc := shiftedEffectivePairKernel_cross_eq α β hα hβ t
  change pairObservableCross α α P = pairObservableCross α α (fun r=>F r*H r) -
    N*pairObservableCross α α F - M*pairObservableCross α α H at ha
  change pairObservableCross β β P = pairObservableCross β β (fun r=>F r*H r) -
    N*pairObservableCross β β F - M*pairObservableCross β β H at hb
  change pairObservableCross α β P = pairObservableCross α β (fun r=>F r*H r) -
    N*pairObservableCross α β F - M*pairObservableCross α β H at hc
  unfold shiftedMixedEnergyCorrection
  change pairObservableEnergy α β P =
    covarianceEnergyCorrection M N (pairObservableEnergy α β F) (pairObservableEnergy α β H)
      (pairObservableEnergy α β (fun r=>F r*H r))
  unfold pairObservableEnergy observableEnergy covarianceEnergyCorrection pairObservableMoment pairObservableCross
  change pairObservableCross α α P+pairObservableCross β β P-2*pairObservableCross α β P =
    (pairObservableCross α α (fun r=>F r*H r)+pairObservableCross β β (fun r=>F r*H r)-2*pairObservableCross α β (fun r=>F r*H r))-
      N*(pairObservableCross α α F+pairObservableCross β β F-2*pairObservableCross α β F)-
      M*(pairObservableCross α α H+pairObservableCross β β H-2*pairObservableCross α β H)
  rw [ha,hb,hc]
  ring

theorem shiftedMixtureEnergyCorrection_eq_effective (α:Measure E) [IsProbabilityMeasure α]
    (hα:∀ᵐ x:E ∂α, ‖x‖≤2) {L:ℝ} (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] :
    shiftedMixtureEnergyCorrection α lam =
      pairObservableEnergy α (unitBallProb:Measure E) (shiftedMixtureEffectiveKernel (E:=E) lam) := by
  let β : Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤2 := normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1)
    measurableSet_closedBall (closedBall_subset_closedBall (by norm_num))
  let P := shiftedMixtureEffectiveKernel (E:=E) lam
  let A := fun t : ShiftParams L × ShiftParams L => pairObservableCross α α (shiftedEffectivePairKernel (E:=E) t)
  let B := fun t : ShiftParams L × ShiftParams L => pairObservableCross β β (shiftedEffectivePairKernel (E:=E) t)
  let C := fun t : ShiftParams L × ShiftParams L => pairObservableCross α β (shiftedEffectivePairKernel (E:=E) t)
  let κ := lam.prod lam
  obtain ⟨hA,ha⟩ := shiftedMixtureEffectiveKernel_cross α α hα hα lam
  obtain ⟨hB,hb⟩ := shiftedMixtureEffectiveKernel_cross β β hβ hβ lam
  obtain ⟨hC,hc⟩ := shiftedMixtureEffectiveKernel_cross α β hα hβ lam
  unfold shiftedMixtureEnergyCorrection
  simp_rw [←shiftedEffectivePairKernel_energy_eq α hα]
  change (∫ t, A t+B t-2*C t ∂κ)=pairObservableCross α α P+
    pairObservableCross β β P-2*pairObservableCross α β P
  rw [show pairObservableCross α α P=(∫ t,A t ∂κ) from ha,
    show pairObservableCross β β P=(∫ t,B t ∂κ) from hb,
    show pairObservableCross α β P=(∫ t,C t ∂κ) from hc]
  calc
    _ = (∫ t, A t+B t ∂κ)-(∫ t, 2*C t ∂κ) :=
      integral_sub (hA.add hB) (hC.const_mul 2)
    _ = ((∫ t,A t ∂κ)+(∫ t,B t ∂κ))-(∫ t, 2*C t ∂κ) := by
      congr 1
      exact integral_add hA hB
    _ = _ := by rw [integral_const_mul]

#print axioms shiftedMixtureEffectiveKernel_cross
#print axioms shiftedEffectivePairKernel_cross_eq
#print axioms shiftedEffectivePairKernel_energy_eq
#print axioms shiftedMixtureEnergyCorrection_eq_effective
end
end PowerDistance
