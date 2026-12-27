/- SPDX-License-Identifier: MIT -/
import UniformShiftedUnitResidual
import ActualShiftedLocalExpansion
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actualUnitBallEnergy_bound_of_kernel (J:ℝ→ℝ) (hJ:Continuous J)
    (C:ℝ) (hD : ∀ r∈Icc (0:ℝ) 4, |J r|≤C) :
    ∀ (K:Set E) (_hK:MeasurableSet K)
      (_hsub:K⊆closedBall (0:E) 2)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1)),
      let B:=closedBall (0:E) 1
      let δ:=(volume:Measure E).real (K\B)/(volume:Measure E).real B
      |pairObservableEnergy (normalizedVolume K) (unitBallProb:Measure E) J|≤4*C*δ^2 := by
  intro K hK hsub hv
  let B:=closedBall (0:E) 1
  let U := ((volume:Measure E) B)⁻¹ • (volume:Measure E).restrict (K∪B)
  let μ := (volume:Measure E)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hBpos : μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hUsub : K∪B⊆closedBall (0:E) 2 :=
    union_subset hsub (closedBall_subset_closedBall (by norm_num))
  have hUfin : μ (K∪B)≠⊤ := measure_ne_top_of_subset hUsub measure_closedBall_lt_top.ne
  have hUf : IsFiniteMeasure U := by
    refine ⟨?_⟩
    dsimp only [U]
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hBpos).lt_top hUfin.lt_top
  let _ : IsFiniteMeasure U := hUf
  have hu : ∀ᵐ x:E ∂U, ‖x‖≤2 := by
    dsimp only [U]
    rw [←Measure.restrict_smul]
    filter_upwards [ae_restrict_mem (μ:=(μ B)⁻¹ • μ) (hK.union hB)] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hUsub hx
  have hUbound : ∀ᵐ z:E×E ∂U.prod U, |J (dist z.1 z.2)|≤C := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=U)).tendsto_ae.eventually hu,
      (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=U)).tendsto_ae.eventually hu] with z hz hz'
    have hd : dist z.1 z.2≤4 := by rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2]
    have hh := hD _ (show dist z.1 z.2∈Icc (0:ℝ) 4 from ⟨dist_nonneg,hd⟩)
    exact hh
  have hI : Integrable (fun z:E×E=>J (dist z.1 z.2)) (U.prod U) := by
    apply Integrable.of_bound (hJ.comp continuous_dist).aestronglyMeasurable C
    change ∀ᵐ z:E×E ∂U.prod U, ‖J (dist z.1 z.2)‖≤C
    simpa only [Real.norm_eq_abs] using hUbound
  exact normalizedPairEnergy_mismatch_bound μ K B hK hB hv hBfin hBpos J C hI hUbound


theorem shiftedBallObservable_uniform_bound {L a p r:ℝ}
    (ha:0≤a) (hA:a≤L) (hp1:1/2≤p) (hp2:p≤1) (hr:r∈Icc (0:ℝ) 4) :
    |shiftedBallObservable a p r|≤2*(1+L+16) := by
  have hL : 0≤L := ha.trans hA
  have hbase : a+r^2≤1+L+16 := by
    have hsq := pow_le_pow_left₀ hr.1 hr.2 2
    linarith
  change |shiftedSquaredProfile a p (r^2)|≤_
  rw [←Real.norm_eq_abs]
  exact shiftedSquaredProfile_uniform_bound ha (by linarith) hp2 (sq_nonneg _) hbase (by linarith)

theorem unitBallPairMoment_le_kernel (J:ℝ→ℝ) (hJ:Continuous J)
    (C:ℝ) (hD:∀ r∈Icc (0:ℝ) 4, |J r|≤C) :
    pairObservableMoment (unitBallProb:Measure E) J ≤ C := by
  let β:Measure E := unitBallProb
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβ : ∀ᵐ x:E ∂β, ‖x‖≤1 :=
    normalizedVolume_norm_bound_of_subset (closedBall (0:E) 1) measurableSet_closedBall Subset.rfl
  have hInt := boundedLaws_pairObservable_integrable β β hβ hβ J hJ
  have hle : ∀ᵐ z:E×E ∂β.prod β, J (dist z.1 z.2) ≤ C := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=β) (ν:=β)).tendsto_ae.eventually hβ,
      (Measure.quasiMeasurePreserving_snd (μ:=β) (ν:=β)).tendsto_ae.eventually hβ] with z hz hz'
    have hd : dist z.1 z.2≤4 := by rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2]
    exact (le_abs_self _).trans (hD _ ⟨dist_nonneg,hd⟩)
  unfold pairObservableMoment
  exact (integral_mono_ae hInt (integrable_const C) hle).trans_eq (by simp)

#print axioms actualUnitBallEnergy_bound_of_kernel
#print axioms shiftedBallObservable_uniform_bound
#print axioms unitBallPairMoment_le_kernel
end
end PowerDistance
