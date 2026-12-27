/- SPDX-License-Identifier: MIT -/
import ActualShiftedLocalLower
import SymmetricSharpMomentLower
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transfer the actual local covariance lower bound to a sharp geometric
moment lower bound; only the positivity of its boundary coefficient is needed. -/
theorem actualShiftedHausdorffLower_transfer
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    (hk:0<shiftedMixedLocalFactor e a b s t)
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
      shiftedMixedLocalFactor e a b s t*c-ε ≤
      (pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let k := shiftedMixedLocalFactor e a b s t
  let η := min (k/2) (ε/(2*(1+|c|+k)))
  have hden : 0<2*(1+|c|+k) := by dsimp [k] at *; positivity
  have hη : 0<η := lt_min (by dsimp [k]; positivity) (div_pos hε hden)
  have hηk : η≤k/2 := min_le_left _ _
  have hηe : η*(|c|+k)≤ε := by
    have h := (le_div_iff₀ hden).mp (min_le_right (k/2) (ε/(2*(1+|c|+k))))
    nlinarith only [h,hη,show 0≤η*|c| by positivity,show 0≤η*k by exact mul_nonneg hη.le hk.le]
  obtain ⟨h₀,hh₀,hLocal⟩ := actualShiftedLocalCovariance_lower e he hd ha hb hs0 hs1 ht0 ht1 hη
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

theorem actualShiftedHausdorffLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    (hk:0<shiftedMixedLocalFactor e a b s t)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixedLocalFactor e a b s t*outwardSharpMomentCoefficient e-ε ≤
      (pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  have h := actualShiftedHausdorffLower_transfer e he hd ha hb hs0 hs1 ht0 ht1 hk
    (fun _=>True) (outwardSharpMomentCoefficient e)
    (by
      intro ξ hξ
      filter_upwards [all_convex_sharp_moment_lower_uniform e he hd hξ] with h hM
      intro K hK hcv hv _ hH
      exact hM K hcv hv.symm (by rwa [hK.closure_eq])) hε
  filter_upwards [h] with x hx
  intro K hK hcv hb hv hc hH
  exact hx K hK hcv hb hv hc trivial hH

theorem actualShiftedSymmetricHausdorffLower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    (hk:0<shiftedMixedLocalFactor e a b s t)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 → originSymmetric K →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixedLocalFactor e a b s t*(2*outwardSharpMomentCoefficient e)-ε ≤
      (pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  apply actualShiftedHausdorffLower_transfer e he hd ha hb hs0 hs1 ht0 ht1 hk
    originSymmetric (2*outwardSharpMomentCoefficient e) _ hε
  intro ξ hξ
  filter_upwards [symmetric_convex_sharp_moment_lower_uniform e he hd hξ] with h hM
  intro K hK hcv hv hsym hH
  exact hM K hcv hv.symm hsym (by rwa [hK.closure_eq])

#print axioms actualShiftedHausdorffLower_transfer
#print axioms actualShiftedHausdorffLower
#print axioms actualShiftedSymmetricHausdorffLower
end
end PowerDistance
