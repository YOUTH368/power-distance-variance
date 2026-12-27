/- SPDX-License-Identifier: MIT -/
import UniformShiftedCovarianceBounds
set_option warningAsError true
set_option maxHeartbeats 800000
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {a b p q : P→ℝ}

theorem shiftedBallObservable_continuousOn_param (ha:ContinuousOn a S) (hp:ContinuousOn p S)
    (hP:∀ x∈S, 0<p x) (r:ℝ) :
    ContinuousOn (fun x => shiftedBallObservable (a x) (p x) r) S := by
  unfold shiftedBallObservable
  exact ((ha.add continuousOn_const).rpow hp (fun x hx => .inr (hP x hx))).sub
    (ha.rpow hp (fun x hx => .inr (hP x hx)))

theorem shiftedPairCross_continuousOn_param (μ ν:Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hD:∀ᵐ z:E×E ∂μ.prod ν, dist z.1 z.2≤4)
    {L:ℝ} (ha:ContinuousOn a S) (hp:ContinuousOn p S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) :
    ContinuousOn (fun x => pairObservableCross μ ν (shiftedBallObservable (a x) (p x))) S := by
  unfold pairObservableCross
  apply continuousOn_of_dominated (bound:=fun _ : E×E => 2*(1+L+16))
  · intro x hx
    exact ((shiftedBallObservable_continuous _ (show 0<p x by have := (hP x hx).1; linarith)).comp
      continuous_dist).aestronglyMeasurable
  · intro x hx
    filter_upwards [hD] with z hz
    rw [Real.norm_eq_abs]
    exact shiftedBallObservable_uniform_bound (hA x hx).1 (hA x hx).2 (hP x hx).1 (hP x hx).2 ⟨dist_nonneg,hz⟩
  · exact integrable_const _
  · exact ae_of_all _ (fun z => shiftedBallObservable_continuousOn_param ha hp
      (fun x hx => by have := (hP x hx).1; linarith) (dist z.1 z.2))

theorem mixedPairCross_continuousOn_param (μ ν:Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hD:∀ᵐ z:E×E ∂μ.prod ν, dist z.1 z.2≤4)
    {L:ℝ} (ha:ContinuousOn a S) (hb:ContinuousOn b S) (hp:ContinuousOn p S) (hq:ContinuousOn q S)
    (hA:∀ x∈S, 0≤a x ∧ a x≤L) (hB:∀ x∈S, 0≤b x ∧ b x≤L)
    (hP:∀ x∈S, 1/2≤p x ∧ p x≤1) (hQ:∀ x∈S, 1/2≤q x ∧ q x≤1) :
    ContinuousOn (fun x => pairObservableCross μ ν
      (fun r => shiftedBallObservable (a x) (p x) r*shiftedBallObservable (b x) (q x) r)) S := by
  unfold pairObservableCross
  apply continuousOn_of_dominated (bound:=fun _ : E×E => (2*(1+L+16))^2)
  · intro x hx
    exact (((shiftedBallObservable_continuous _ (show 0<p x by have := (hP x hx).1; linarith)).comp
      continuous_dist).mul ((shiftedBallObservable_continuous _ (show 0<q x by have := (hQ x hx).1; linarith)).comp
      continuous_dist)).aestronglyMeasurable
  · intro x hx
    filter_upwards [hD] with z hz
    have h1 := shiftedBallObservable_uniform_bound (hA x hx).1 (hA x hx).2 (hP x hx).1 (hP x hx).2
      (r:=dist z.1 z.2) ⟨dist_nonneg,hz⟩
    have h2 := shiftedBallObservable_uniform_bound (hB x hx).1 (hB x hx).2 (hQ x hx).1 (hQ x hx).2
      (r:=dist z.1 z.2) ⟨dist_nonneg,hz⟩
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · exact integrable_const _
  · exact ae_of_all _ (fun z => (shiftedBallObservable_continuousOn_param ha hp
      (fun x hx => by have := (hP x hx).1; linarith) (dist z.1 z.2)).mul
      (shiftedBallObservable_continuousOn_param hb hq
      (fun x hx => by have := (hQ x hx).1; linarith) (dist z.1 z.2)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded_cross_distance_ae_four (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:∀ᵐ x:E ∂μ, ‖x‖≤2) (hν:∀ᵐ x:E ∂ν, ‖x‖≤2) :
    ∀ᵐ z:E×E ∂μ.prod ν, dist z.1 z.2≤4 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).tendsto_ae.eventually hμ,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).tendsto_ae.eventually hν] with z hz hz'
  rw [dist_eq_norm]
  linarith [norm_sub_le z.1 z.2]

#print axioms shiftedBallObservable_continuousOn_param
#print axioms shiftedPairCross_continuousOn_param
#print axioms mixedPairCross_continuousOn_param
#print axioms bounded_cross_distance_ae_four
end
end PowerDistance
