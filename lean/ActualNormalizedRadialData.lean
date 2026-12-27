/- SPDX-License-Identifier: MIT -/
import ActualRelativeVolumeMoment
import BoundedClosedStarPowerVariance
import R78WitnessMismatchScalar
import SymmetricCentroid
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace PowerDistance
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual unit-volume normalized image of a bounded closed unit-contained
star body. Its radial power density has mean one, and exactly accounts
for the physical mismatch and quadratic moment. -/
theorem actual_unitNormalized_starRadialData
    (K:Set E) (hK:IsClosed K) (h0:0∈K) (hstar:StarConvex ℝ 0 K)
    (hsub:K⊆closedBall (0:E) 1) (hd:0<Module.finrank ℝ E)
    (hvol:(volume:Measure E) K≠0) :
    let μ : Measure E := unitBallProb
    let σ : Measure E := ballDirectionProb
    let d := Module.finrank ℝ E
    let v := μ.real K
    let a := √(v^(2/(d:ℝ)))
    let N := (fun x:E=>a•x) ⁻¹' K
    let g := fun u:E=>(starRayLength K u)^d/v
    0<a ∧ a≤1 ∧ a^d=v ∧ IsClosed N ∧ (volume:Measure E) N=volume (closedBall (0:E) 1) ∧
      Integrable g σ ∧ Integrable (fun u=>(g u)^(1+2/(d:ℝ))) σ ∧
      Integrable (fun u=>(g u-1)^2) σ ∧ (∫ u,g u ∂σ)=1 ∧
      geometryMismatch N=(∫ u,|g u-1| ∂σ)/2 ∧
      ((∫ x:E,‖x‖^2 ∂normalizedVolume N)-(∫ x:E,‖x‖^2 ∂μ))=
        ((d:ℝ)/((d:ℝ)+2))*((∫ u,(g u)^(1+2/(d:ℝ)) ∂σ)-1) := by
  dsimp only
  let μ:Measure E := unitBallProb
  let σ:Measure E := ballDirectionProb
  let d := Module.finrank ℝ E
  let v := μ.real K
  let a := √(v^(2/(d:ℝ)))
  let N := (fun x:E=>a•x) ⁻¹' K
  let B := closedBall (0:E) 1
  let Ba := closedBall (0:E) a
  let g := fun u:E=>(starRayLength K u)^d/v
  obtain ⟨hμK,_⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  have hv : 0<v := ENNReal.toReal_pos hμK (measure_ne_top μ _)
  have hv1 : v≤1 := by
    have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) (show μ K≤1 from prob_le_one)
    simpa only [v,Measure.real,ENNReal.toReal_one] using h
  obtain ⟨hk,_,had⟩ := relative_volume_matching_scale d hd v hv
  have ha : 0<a := Real.sqrt_pos.2 hk
  have ha1 : a≤1 := by
    by_contra! h
    have hh : (1:ℝ)^d<a^d := pow_lt_pow_left₀ h zero_le_one hd.ne'
    rw [one_pow,had] at hh
    exact (not_lt_of_ge hv1) hh
  obtain ⟨_,hV,_⟩ := power_volume_matching_ball K hK.measurableSet hsub hd hvol
  change (volume:Measure E) Ba=volume K at hV
  have hBaSub : Ba⊆B := closedBall_subset_closedBall ha1
  have hμeq : μ K=μ Ba := by
    rw [show μ K=(volume:Measure E) K/(volume:Measure E) B from unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub,
      show μ Ba=(volume:Measure E) Ba/(volume:Measure E) B from unitBallProb_apply_eq_relative_volume Ba measurableSet_closedBall hBaSub,hV]
  have hN : IsClosed N := hK.preimage (continuous_const.smul continuous_id)
  have hPre : (fun x:E=>a•x) ⁻¹' Ba=B := by
    simpa only [zero_add,mul_one] using affinity_preimage_closedBall (0:E) a 1 ha
  have hNVol : (volume:Measure E) N=volume B := by
    have hkV := volume_affinity_preimage K hK.measurableSet (0:E) a ha
    have hbV := volume_affinity_preimage Ba measurableSet_closedBall (0:E) a ha
    simp only [zero_add] at hkV hbV
    change (volume:Measure E) N=_ at hkV
    rw [hPre,hV] at hbV
    exact hkV.trans hbV.symm
  obtain ⟨hg,hgp,hSq,hmean,hδ,hG⟩ := actualRelativeVolumeRadialData K hK h0 hstar hsub hd hvol ha ha1 hμeq
  change Integrable (fun u:E=>(starRayLength K u)^d/a^d) σ at hg
  change Integrable (fun u:E=>((starRayLength K u)^d/a^d)^(1+2/(d:ℝ))) σ at hgp
  change Integrable (fun u:E=>((starRayLength K u)^d/a^d-1)^2) σ at hSq
  change (∫ u:E,(starRayLength K u)^d/a^d ∂σ)=1 at hmean
  change (∫ u:E,|(starRayLength K u)^d/a^d-1| ∂σ)/2=μ.real (K\Ba)/μ.real Ba at hδ
  change (∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2-(∫ x:E,‖x‖^2 ∂μ)=
    ((d:ℝ)/((d:ℝ)+2))*((∫ u:E,((starRayLength K u)^d/a^d)^(1+2/(d:ℝ))∂σ)-1) at hG
  have had' : a^d=v := had
  rw [had'] at hg hgp hSq hmean hδ hG
  have hMap : (normalizedVolume N).map (fun x:E=>a•x)=normalizedVolume K := by
    simpa only [N,zero_add] using normalizedVolume_map_affinity K hK.measurableSet (0:E) a ha
  have hQ : (∫ x:E,‖x‖^2 ∂normalizedVolume K)/a^2=(∫ x:E,‖x‖^2 ∂normalizedVolume N) := by
    rw [←hMap,secondMoment_map_dilation _ ha]
    field_simp [ha.ne']
  have hδphys : geometryMismatch N=μ.real (K\Ba)/μ.real Ba := by
    have hPreDiff : (fun x:E=>a•x) ⁻¹' (K\Ba)=N\B := by rw [preimage_sdiff,hPre]
    have hV1 := volume_affinity_preimage (K\Ba) (hK.measurableSet.diff measurableSet_closedBall) (0:E) a ha
    have hV2 := volume_affinity_preimage Ba measurableSet_closedBall (0:E) a ha
    simp only [zero_add] at hV1 hV2
    rw [hPreDiff] at hV1
    rw [hPre] at hV2
    unfold geometryMismatch
    change (volume:Measure E).real (N\B)/(volume:Measure E).real B=μ.real (K\Ba)/μ.real Ba
    rw [Measure.real,Measure.real,hV1,hV2,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _))]
    have hBaPos : 0<(volume:Measure E).real Ba := ENNReal.toReal_pos
      (measure_closedBall_pos volume (0:E) ha).ne' measure_closedBall_lt_top.ne
    have hBPos : 0<(volume:Measure E).real B := ENNReal.toReal_pos
      (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
    have hDiffSub : K\Ba⊆B := sdiff_subset.trans hsub
    rw [Measure.real,Measure.real,show μ (K\Ba)=(volume:Measure E) (K\Ba)/(volume:Measure E) B from
      unitBallProb_apply_eq_relative_volume (K\Ba) (hK.measurableSet.diff measurableSet_closedBall) hDiffSub,
      show μ Ba=(volume:Measure E) Ba/(volume:Measure E) B from unitBallProb_apply_eq_relative_volume Ba measurableSet_closedBall hBaSub,
      ENNReal.toReal_div,ENNReal.toReal_div]
    field_simp [show (volume Ba).toReal ≠ 0 from hBaPos.ne',show (volume B).toReal ≠ 0 from hBPos.ne']
  rw [hQ] at hG
  exact ⟨ha,ha1,had',hN,hNVol,hg,hgp,hSq,hmean,hδphys.trans hδ.symm,hG⟩

#print axioms actual_unitNormalized_starRadialData
end PowerDistance
