/- SPDX-License-Identifier: MIT -/
import ActualRelativeVolumeShell
import BoundedClosedStarPowerVariance
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter ConvexDistancePolar
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Move the unit-contained sharp relative-volume moment estimate back to the
actual equal-volume star bodies near the unit ball by exact homothety. -/
theorem actualUnitBallRelativeVolumeMoment_shell_lower
    (hd : 0<Module.finrank ℝ E)
    {ε : ℝ} (hε:0<ε) (hεd:ε≤1/(Module.finrank ℝ E:ℝ)) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h)),
      (4/(Module.finrank ℝ E:ℝ)-4*ε)*
        ((volume:Measure E).real (K\closedBall (0:E) 1)/
          (volume:Measure E).real (closedBall (0:E) 1))^2 ≤
      (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)) := by
  obtain ⟨h₀,hh₀,hLower⟩ := actualRelativeVolumeMoment_shell_lower (E:=E)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num) hd hε hεd
  let h := min 1 h₀
  have hh:0<h := lt_min zero_lt_one hh₀
  refine ⟨h,hh,?_⟩
  intro K hK h0 hstar hv hIn hOut
  let B := closedBall (0:E) 1
  let B₀ := closedBall (0:E) (1/2)
  let f : E→E := fun x=> (2:ℝ)•x
  let L := f ⁻¹' K
  have hf : Continuous f := continuous_const.smul continuous_id
  have hL : IsClosed L := hK.preimage hf
  have hL0 : 0∈L := by simpa [L,f] using h0
  have hLs : StarConvex ℝ 0 L := by
    apply StarConvex.preimage_smul
    simpa only [smul_zero] using hstar
  have hm1 : h≤1 := min_le_left _ _
  have hm0 : h≤h₀ := min_le_right _ _
  have hLsub : L⊆closedBall (0:E) 1 := by
    intro x hx
    have hx' := hOut hx
    change (2:ℝ)•x∈closedBall (0:E) (1+h) at hx'
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hx'
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hLB : f ⁻¹' B=B₀ := by
    have := affinity_preimage_closedBall (0:E) 2 (1/2) (by norm_num)
    simpa only [zero_add,show (2:ℝ)*(1/2)=1 by norm_num] using this
  let J := ENNReal.ofReal (((2:ℝ)^Module.finrank ℝ E)⁻¹)
  have hJ : J≠0 := ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by norm_num) _)) |>.ne'
  have hJt : J≠⊤ := ENNReal.ofReal_ne_top
  have hLV : (volume:Measure E) L=J*(volume:Measure E) K := by
    simpa only [zero_add] using volume_affinity_preimage K hK.measurableSet (0:E) 2 (by norm_num)
  have hBV : (volume:Measure E) B₀=J*(volume:Measure E) B := by
    rw [←hLB]
    simpa only [zero_add] using volume_affinity_preimage B measurableSet_closedBall (0:E) 2 (by norm_num)
  have hV : (volume:Measure E) B≠0 := (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVt : (volume:Measure E) B≠⊤ := measure_closedBall_lt_top.ne
  have hLV0 : (volume:Measure E) L≠0 := by rw [hLV,hv]; exact mul_ne_zero hJ hV
  have hBsub : B₀⊆closedBall (0:E) 1 := closedBall_subset_closedBall (by norm_num)
  have hηL := unitBallProb_apply_eq_relative_volume L hL.measurableSet hLsub
  have hηB := unitBallProb_apply_eq_relative_volume B₀ measurableSet_closedBall hBsub
  have hηeq : (unitBallProb:Measure E) L=unitBallProb B₀ := by rw [hηL,hηB,hLV,hBV,hv]
  have hLIn : closedBall (0:E) (1/2-h₀)⊆L := by
    intro x hx
    apply hIn
    change (2:ℝ)•x∈closedBall (0:E) (1-h)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [mem_closedBall,dist_zero_right] at hx
    linarith
  have hLOut : L⊆closedBall (0:E) (1/2+h₀) := by
    intro x hx
    have hx' := hOut hx
    change (2:ℝ)•x∈closedBall (0:E) (1+h) at hx'
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hx'
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hDiff : L\B₀=f ⁻¹' (K\B) := by rw [←hLB]; rfl
  have hDV : (volume:Measure E) (L\B₀)=J*(volume:Measure E) (K\B) := by
    rw [hDiff]
    simpa only [zero_add] using volume_affinity_preimage (K\B)
      (hK.measurableSet.diff measurableSet_closedBall) (0:E) 2 (by norm_num)
  have hηD := unitBallProb_apply_eq_relative_volume (L\B₀)
    (hL.measurableSet.diff measurableSet_closedBall) (sdiff_subset.trans hLsub)
  have hδ : (unitBallProb:Measure E).real (L\B₀)/unitBallProb.real B₀=
      (volume:Measure E).real (K\B)/(volume:Measure E).real B := by
    unfold Measure.real
    rw [hηD,hηB,hDV,hBV]
    simp only [ENNReal.toReal_div,ENNReal.toReal_mul]
    have hJR : J.toReal≠0 := (ENNReal.toReal_pos hJ hJt).ne'
    have hVR : ((volume:Measure E) B).toReal≠0 := (ENNReal.toReal_pos hV hVt).ne'
    have hVR' : ((volume:Measure E) (closedBall (0:E) 1)).toReal≠0 := hVR
    field_simp [hJR,hVR,hVR']
  have hmap : (normalizedVolume L).map f=normalizedVolume K := by
    simpa only [zero_add] using normalizedVolume_map_affinity K hK.measurableSet (0:E) 2 (by norm_num)
  have hQ := secondMoment_map_dilation (normalizedVolume L) (show (0:ℝ)<2 by norm_num)
  change (∫ x:E,‖x‖^2 ∂((normalizedVolume L).map f))=_ at hQ
  rw [hmap] at hQ
  have hl := hLower L hL hL0 hLs hLsub hLV0 hηeq hLIn hLOut
  rw [hδ] at hl
  change (4/(Module.finrank ℝ E:ℝ)-4*ε)*_ ≤ _
  convert hl using 1
  rw [hQ]
  ring
#print axioms actualUnitBallRelativeVolumeMoment_shell_lower
end
end PowerDistance
