/- SPDX-License-Identifier: MIT -/
import PureMixtureEndpointRigidity
import ActualMismatchEnergyExact
set_option warningAsError true
set_option maxHeartbeats 0
namespace PowerDistance
open MeasureTheory Metric Set Filter Real ConvexDistancePolar
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actualUnitBallMismatchEnergy_exact (J:ℝ→ℝ) (hJ:Continuous J)
    (K:Set E) (hK:MeasurableSet K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    (hmiss:(volume:Measure E) (K\closedBall (0:E) 1)≠0) :
    let B:=closedBall (0:E) 1
    let δ:=(volume:Measure E).real (K\B)/(volume:Measure E).real B
    pairObservableEnergy (normalizedVolume K) (unitBallProb:Measure E) J =
      δ^2*pairObservableEnergy (normalizedVolume (K\B)) (normalizedVolume (B\K)) J := by
  dsimp only
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_bound_of_continuousOn hJ.continuousOn
  let C:=max D 0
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
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_left _ _)
  have hI : Integrable (fun z:E×E=>J (dist z.1 z.2)) (U.prod U) := by
    apply Integrable.of_bound (hJ.comp continuous_dist).aestronglyMeasurable C
    change ∀ᵐ z:E×E ∂U.prod U, ‖J (dist z.1 z.2)‖≤C
    simpa only [Real.norm_eq_abs] using hUbound
  exact normalizedPairEnergy_mismatch_exact μ K B hK hB hv hBfin hBpos hmiss J hI


/-- The positive and negative mismatch distributions of equal-volume
centered sets have equal projected means, even if neither mean is zero. -/
theorem actualUnitBallMismatch_projectedMean_equal
    (K:Set E) (hK:MeasurableSet K) (hsub:K⊆closedBall (0:E) 2)
    (hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
    (_hmiss:(volume:Measure E) (K\closedBall (0:E) 1)≠0)
    (hcent:(∫ x:E,x ∂normalizedVolume K)=0) (v:E) :
    (∫ x:E,⟪x,v⟫_ℝ ∂normalizedVolume (K\closedBall (0:E) 1)) =
      ∫ x:E,⟪x,v⟫_ℝ ∂normalizedVolume (closedBall (0:E) 1\K) := by
  let μ : Measure E:=volume
  let B := closedBall (0:E) 1
  let F := fun x:E=>⟪x,v⟫_ℝ
  have hB : MeasurableSet B := measurableSet_closedBall
  have hBsub : B⊆closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  have hB0 : μ B≠0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hK0 : μ K≠0 := hv.trans_ne hB0
  have hKfin : μ K≠⊤ := hv.trans_ne hBfin
  let _ : IsProbabilityMeasure (normalizedVolume K) := normalizedVolume_probability K hK0 hKfin
  let _ : IsProbabilityMeasure (unitBallProb:Measure E) := unitBallProb_isProbabilityMeasure
  have hKae : ∀ᵐ x ∂normalizedVolume K, ‖x‖≤2 := normalizedVolume_norm_bound_of_subset K hK hsub
  have hBae : ∀ᵐ x ∂(unitBallProb:Measure E), ‖x‖≤2 :=
    normalizedVolume_norm_bound_of_subset B hB hBsub
  have hKmean := boundedLaw_projection_mean_zero (normalizedVolume K) hKae hcent v
  have hBmean := boundedLaw_projection_mean_zero (unitBallProb:Measure E) hBae unitBallProb_centroid_zero v
  have hrawK : ∫ x,F x ∂(μ.restrict K)=0 := by
    change (∫ x,F x ∂normalizedVolume K)=0 at hKmean
    unfold normalizedVolume at hKmean
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at hKmean
    exact (mul_eq_zero.mp hKmean).resolve_left (inv_ne_zero (ENNReal.toReal_pos hK0 hKfin).ne')
  have hrawB : ∫ x,F x ∂(μ.restrict B)=0 := by
    change (∫ x,F x ∂normalizedVolume B)=0 at hBmean
    unfold normalizedVolume at hBmean
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at hBmean
    exact (mul_eq_zero.mp hBmean).resolve_left (inv_ne_zero (ENNReal.toReal_pos hB0 hBfin).ne')
  have hInt (S:Set E) (hS:MeasurableSet S) (hSsub:S⊆closedBall (0:E) 2) :
      Integrable F (μ.restrict S) := by
    let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr
      (measure_ne_top_of_subset hSsub measure_closedBall_lt_top.ne)
    apply Integrable.of_bound (show Continuous F by unfold F; fun_prop).aestronglyMeasurable (2*‖v‖)
    filter_upwards [ae_restrict_mem (μ:=μ) hS] with x hx
    have hxb : ‖x‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hSsub hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxb (norm_nonneg _))
  have hKsplit := Measure.restrict_inter_add_sdiff (μ:=μ) K hB
  have hBsplit := Measure.restrict_inter_add_sdiff (μ:=μ) B hK
  have hKI := hInt (K∩B) (hK.inter hB) (inter_subset_left.trans hsub)
  have hAI := hInt (K\B) (hK.diff hB) (sdiff_subset.trans hsub)
  have hBI := hInt (B\K) (hB.diff hK) (sdiff_subset.trans hBsub)
  have hKsum : (∫ x,F x ∂(μ.restrict (K∩B)))+(∫ x,F x ∂(μ.restrict (K\B)))=0 := by
    rw [←integral_add_measure hKI hAI,hKsplit]
    exact hrawK
  have hBsum : (∫ x,F x ∂(μ.restrict (K∩B)))+(∫ x,F x ∂(μ.restrict (B\K)))=0 := by
    rw [inter_comm K B,←integral_add_measure (by rwa [inter_comm B K]) hBI,hBsplit]
    exact hrawB
  have hs : μ (K\B)=μ (B\K) :=
    measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hv (measure_ne_top_of_subset inter_subset_right hBfin)
  have hIeq : (∫ x,F x ∂(μ.restrict (K\B))) = ∫ x,F x ∂(μ.restrict (B\K)) := by linarith
  change (∫ x,F x ∂normalizedVolume (K\B))=∫ x,F x ∂normalizedVolume (B\K)
  unfold normalizedVolume
  rw [integral_smul_measure,integral_smul_measure,hs,hIeq]

#print axioms actualUnitBallMismatchEnergy_exact
#print axioms actualUnitBallMismatch_projectedMean_equal
end
end PowerDistance
