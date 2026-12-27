/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureLocalLower
import ActualGeometricSaturation
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual sharp lower coefficients for every compact finite nonzero positive
mixture of the shifted powers, using the universal geometric moment laws. -/
theorem actualShiftedMixtureRelativeVolumeLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h))
      (_hc:(∫ x:E,x ∂normalizedVolume K)=0),
      (4*shiftedMixtureLocalFactor e lam/(Module.finrank ℝ E:ℝ)-ε)*
        ((volume:Measure E).real (K\closedBall (0:E) 1)/
          (volume:Measure E).real (closedBall (0:E) 1))^2 ≤
      shiftedMixtureVarianceDeficit K lam := by
  have hk := actualShiftedMixtureLocalFactor_pos e he hd hL lam hlam
  let k := shiftedMixtureLocalFactor e lam
  let d:ℝ := Module.finrank ℝ E
  have hdpos : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  let η := min (min (k/2) (1/d)) (ε/(1+4*k+4/d))
  have hden : 0<1+4*k+4/d := by dsimp [k]; positivity
  have hη : 0<η := lt_min (lt_min (by dsimp [k]; positivity) (by positivity)) (div_pos hε hden)
  have hηk : η≤k/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η≤1/d := (min_le_left _ _).trans (min_le_right _ _)
  have hηe : η*(1+4*k+4/d)≤ε := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hcoef : 4*k/d-ε≤(k-η)*(4/d-4*η) := by
    rw [show 4*k/d=k*(4/d) by ring]
    nlinarith only [hηe,hη,sq_nonneg η]
  obtain ⟨hM,hhM,hMoment⟩ := actualUnitBallRelativeVolumeMoment_shell_lower (E:=E)
    (show 0<Module.finrank ℝ E by omega) hη hηd
  obtain ⟨hC,hhC,hCov⟩ := actualShiftedMixtureLocalLower e he hd hL lam hη
  let h:=min hM hC
  refine ⟨h,lt_min hhM hhC,?_⟩
  intro K hK h0 hstar hv hIn hOut hc
  have hm : h≤hM := min_le_left _ _
  have hn : h≤hC := min_le_right _ _
  have hL := hMoment K hK h0 hstar hv
    ((closedBall_subset_closedBall (by linarith only [hm])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hm])))
  have hC' := hCov K hK hv
    ((closedBall_subset_closedBall (by linarith only [hn])).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith only [hn]))) hc
  have hkη : 0≤k-η := by change 0<k at hk; linarith only [hηk,hk]
  have hMul := mul_le_mul_of_nonneg_left hL hkη
  rw [←mul_assoc] at hMul
  exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hMul.trans hC')
theorem actualShiftedMixtureHausdorffLower_transfer
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    (P : Set E → Prop) (c:ℝ)
    (hMoment : ∀ ξ>0, ∀ᶠ h:ℝ in 𝓝[>] 0,
      ∀ K:Set E, IsClosed K → Convex ℝ K →
      (volume:Measure E) K=volume (closedBall (0:E) 1) →
      P K → hausdorffDist K (closedBall (0:E) 1)=h →
      c-ξ ≤ ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-
        (∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E)))/h^(((Module.finrank ℝ E:ℝ)+3)/2))
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 → P K →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixtureLocalFactor e lam*c-ε ≤
      (shiftedMixtureVarianceDeficit K lam)/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  have hk := actualShiftedMixtureLocalFactor_pos e he hd hL lam hlam
  let k := shiftedMixtureLocalFactor e lam
  let η := min (k/2) (ε/(2*(1+|c|+k)))
  have hden : 0<2*(1+|c|+k) := by dsimp [k] at *; positivity
  have hη : 0<η := lt_min (by dsimp [k]; positivity) (div_pos hε hden)
  have hηk : η≤k/2 := min_le_left _ _
  have hηe : η*(|c|+k)≤ε := by
    have h := (le_div_iff₀ hden).mp (min_le_right (k/2) (ε/(2*(1+|c|+k))))
    nlinarith only [h,hη,show 0≤η*|c| by positivity,show 0≤η*k by exact mul_nonneg hη.le hk.le]
  obtain ⟨h₀,hh₀,hLocal⟩ := actualShiftedMixtureLocalLower e he hd hL lam hη
  have hsmall : ∀ᶠ h:ℝ in 𝓝[>] 0, h<h₀ :=
    (eventually_lt_nhds hh₀).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),0<h := self_mem_nhdsWithin
  filter_upwards [hsmall,hpos,hMoment η hη] with h hh hhp hM
  intro K hK hcv hbound hv hc hP hH
  have hne : K.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty,measure_empty] at hv
    exact (measure_closedBall_pos (volume:Measure E) 0 zero_lt_one).ne' hv.symm
  have hcomp : IsCompact K := isCompact_of_isClosed_isBounded hK hbound
  obtain ⟨hIn,hOut,_⟩ := compact_convex_hausdorff_annulus_dichotomy K hcomp hcv hne (hH.symm ▸ hhp)
  rw [hH] at hIn hOut
  have hL := hLocal K hK hv ((closedBall_subset_closedBall (by linarith)).trans hIn)
    (hOut.trans (closedBall_subset_closedBall (by linarith))) hc
  have hpow : 0<h^(((Module.finrank ℝ E:ℝ)+3)/2) := Real.rpow_pos_of_pos hhp _
  have hM' := hM K hK hcv hv hP hH
  have hL' := div_le_div_of_nonneg_right hL hpow.le
  simp only [mul_div_assoc] at hL'
  change (k-η)*_ ≤ _ at hL'
  have hmul := mul_le_mul_of_nonneg_left hM' (show 0≤k-η by linarith only [hηk,hk])
  have hscalar : k*c-ε≤(k-η)*(c-η) := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self c) hη.le
    nlinarith only [hηe,hh,sq_nonneg η]
  exact hscalar.trans (hmul.trans hL')

theorem actualShiftedMixtureHausdorffLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixtureLocalFactor e lam*outwardSharpMomentCoefficient e-ε ≤
      (shiftedMixtureVarianceDeficit K lam)/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  have h := actualShiftedMixtureHausdorffLower_transfer e he hd hL lam hlam
    (fun _=>True) (outwardSharpMomentCoefficient e)
    (by
      intro ξ hξ
      filter_upwards [all_convex_sharp_moment_lower_uniform e he hd hξ] with h hM
      intro K hK hcv hv _ hH
      exact hM K hcv hv.symm (by rwa [hK.closure_eq])) hε
  filter_upwards [h] with x hx
  intro K hK hcv hb hv hc hH
  exact hx K hK hcv hb hv hc trivial hH

theorem actualShiftedMixtureSymmetricHausdorffLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {L:ℝ} (hL:0≤L) (lam:Measure (ShiftParams L)) [IsFiniteMeasure lam] (hlam:lam≠0)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 → originSymmetric K →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixtureLocalFactor e lam*(2*outwardSharpMomentCoefficient e)-ε ≤
      (shiftedMixtureVarianceDeficit K lam)/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  apply actualShiftedMixtureHausdorffLower_transfer e he hd hL lam hlam
    originSymmetric (2*outwardSharpMomentCoefficient e) _ hε
  intro ξ hξ
  filter_upwards [symmetric_convex_sharp_moment_lower_uniform e he hd hξ] with h hM
  intro K hK hcv hv hsym hH
  exact hM K hcv hv.symm hsym (by rwa [hK.closure_eq])

#print axioms actualShiftedMixtureRelativeVolumeLower
#print axioms actualShiftedMixtureHausdorffLower_transfer
#print axioms actualShiftedMixtureHausdorffLower
#print axioms actualShiftedMixtureSymmetricHausdorffLower
end
end PowerDistance
