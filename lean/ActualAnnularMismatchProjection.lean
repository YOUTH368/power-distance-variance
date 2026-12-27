/- SPDX-License-Identifier: MIT -/
import PairProjectionEnergy
import MappedMismatchEnergy
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Set Filter Metric ConvexDistancePolar
open scoped ENNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On actual equal-volume thin-shell bodies, the error made by projecting
the signed mismatch onto the sphere is arbitrarily small relative to the
square of the actual mismatch. The common overlap cancels exactly. -/
theorem actualAnnularMismatchProjection_error
    (J:ℝ→ℝ) (hJ:Continuous J) {ε:ℝ} (hε:0<ε) :
    ∃ h>0,∀ K:Set E, MeasurableSet K →
      (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (volume:Measure E) (K\closedBall (0:E) 1)≠0 →
      closedBall (0:E) (1-h)⊆K → K⊆closedBall (0:E) (1+h) →
      let β : Measure E := unitBallProb
      let α := normalizedVolume K
      let σ : Measure E := ballDirectionProb
      let δ := (volume:Measure E).real (K\closedBall (0:E) 1)/(volume:Measure E).real (closedBall (0:E) 1)
      |pairObservableEnergy α β J-pairObservableEnergy (α.map rayDirection) σ J|≤ε*δ^2 := by
  obtain ⟨h₀,hh₀,hProj⟩ := boundedPairProjection_energy_close (E:=E) J hJ hε
  let h:=min h₀ (1/2)
  refine ⟨h,lt_min hh₀ (by norm_num),?_⟩
  intro K hK hv hmiss hin hout
  let B:=closedBall (0:E) 1
  let μ : Measure E:=volume
  let A := setProbability μ (K\B)
  let N := setProbability μ (B\K)
  let U := (μ B)⁻¹ • μ.restrict (K∪B)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hB0 : μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hBfin : μ B≠⊤ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠⊤ := hv.trans_ne hBfin
  have hDiffFin : μ (K\B)≠⊤ := measure_ne_top_of_subset sdiff_subset hKfin
  have hswap : μ (K\B)=μ (B\K) := measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hv
    (measure_ne_top_of_subset inter_subset_right hBfin)
  let _ : IsProbabilityMeasure A := setProbability_probability μ _ hmiss hDiffFin
  let _ : IsProbabilityMeasure N := setProbability_probability μ _ (hswap ▸ hmiss) (hswap ▸ hDiffFin)
  have hAae : ∀ᵐ x∂A,x∈K\B := normalizedVolume_ae_mem _ (hK.diff hB)
  have hNae : ∀ᵐ x∂N,x∈B\K := normalizedVolume_ae_mem _ (hB.diff hK)
  have hh1 : h≤1/2 := min_le_right _ _
  have hh0 : h≤h₀ := min_le_left _ _
  have hAh : ∀ᵐ x∂A,‖x‖≤2 ∧ ‖rayDirection x‖≤2 ∧ dist x (rayDirection x)≤h₀ := by
    filter_upwards [hAae] with x hx
    have hlo : 1<‖x‖ := by
      by_contra! hle
      exact hx.2 (by simpa only [B,mem_closedBall,dist_zero_right] using hle)
    have hhi : ‖x‖≤1+h := by simpa only [mem_closedBall,dist_zero_right] using hout hx.1
    have hx0 : x≠0 := by intro he; rw [he,norm_zero] at hlo; linarith
    refine ⟨by linarith, (norm_rayDirection_le x).trans (by norm_num),?_⟩
    rw [dist_rayDirection_eq x hx0,abs_of_nonneg (by linarith)]
    linarith
  have hNh : ∀ᵐ x∂N,‖x‖≤2 ∧ ‖rayDirection x‖≤2 ∧ dist x (rayDirection x)≤h₀ := by
    filter_upwards [hNae] with x hx
    have hhi : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx.1
    have hlo : 1-h<‖x‖ := by
      by_contra! hle
      exact hx.2 (hin (by simpa only [mem_closedBall,dist_zero_right] using hle))
    have hx0 : x≠0 := by intro he; rw [he,norm_zero] at hlo; linarith
    refine ⟨by linarith, (norm_rayDirection_le x).trans (by norm_num),?_⟩
    rw [dist_rayDirection_eq x hx0,abs_of_nonpos (by linarith)]
    linarith
  have hUsub : K∪B⊆closedBall (0:E) 2 := union_subset
    (hout.trans (closedBall_subset_closedBall (by linarith))) (closedBall_subset_closedBall (by norm_num))
  have hUfin : μ (K∪B)≠⊤ := measure_ne_top_of_subset hUsub measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure U := ⟨by
    dsimp only [U];rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hB0).lt_top hUfin.lt_top⟩
  have hU : ∀ᵐ x∂U,‖x‖≤2 := by
    dsimp only [U];rw [←Measure.restrict_smul]
    filter_upwards [ae_restrict_mem (μ:=(μ B)⁻¹ • μ) (hK.union hB)] with x hx
    simpa only [mem_closedBall,dist_zero_right] using hUsub hx
  let W := U.map rayDirection
  let _ : IsFiniteMeasure W := Measure.isFiniteMeasure_map U rayDirection
  have hW : ∀ᵐ x∂W,‖x‖≤2 := by
    rw [ae_map_iff measurable_rayDirection.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
    exact Eventually.of_forall (fun x=>(norm_rayDirection_le x).trans (by norm_num))
  have hint (ρ:Measure E) [IsFiniteMeasure ρ] (hr:∀ᵐ x∂ρ,‖x‖≤2) :
      Integrable (fun z:E×E=>J (dist z.1 z.2)) (ρ.prod ρ) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_bound_of_continuousOn hJ.continuousOn
    apply Integrable.of_bound (hJ.comp continuous_dist).aestronglyMeasurable C
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=ρ)).tendsto_ae.eventually hr,
      (Measure.quasiMeasurePreserving_snd (μ:=ρ) (ν:=ρ)).tendsto_ae.eventually hr] with z hz hz'
    exact hC _ ⟨dist_nonneg,by change dist z.1 z.2 ≤ 4; rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2]⟩
  have hExact := normalizedPairEnergy_mismatch_exact μ K B hK hB hv hBfin hB0 hmiss J (hint U hU)
  have hExactMap := normalizedPairEnergy_map_mismatch_exact μ K B hK hB hv hBfin hB0 hmiss
    rayDirection measurable_rayDirection J (hint W hW)
  have hErr := hProj A N rayDirection measurable_rayDirection hAh hNh
  dsimp only
  change |pairObservableEnergy (setProbability μ K) (setProbability μ B) J-
    pairObservableEnergy ((setProbability μ K).map rayDirection) ((setProbability μ B).map rayDirection) J|≤
      ε*(μ.real (K\B)/μ.real B)^2
  rw [hExact,hExactMap,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hErr (sq_nonneg _)).trans_eq (mul_comm _ _)
#print axioms actualAnnularMismatchProjection_error
end
end PowerDistance
