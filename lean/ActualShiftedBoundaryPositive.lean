/- SPDX-License-Identifier: MIT -/
import ActualShiftedGeometryWitness
import ActualShiftedUnitGlobalDeficit
import ActualShiftedRelativeVolumeLower
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual local boundary factor is at least the positive global
moment-deficit coefficient. The matching convex witness makes the
signed-energy correction asymptotically vanish, so the bound is unconditional. -/
theorem actualShiftedBoundaryFactor_pos
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1) :
    0<shiftedMixedLocalFactor e a b s t := by
  obtain ⟨L,hGeo,hRatio,hMoment,hCov⟩ := actualShiftedHausdorffWitness e he hd ha hb hs0 hs1 ht0 ht1
  let H := fun x=>hausdorffDist (L x) (closedBall (0:E) 1)
  let A : ℝ := ((Module.finrank ℝ E:ℝ)+3)/2
  let β : Measure E := unitBallProb
  let C := pairObservableCovariance β (shiftedBallObservable a s) (shiftedBallObservable b t)/
    (∫ z:E,‖z‖^2 ∂β)
  have hId : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),0<x := self_mem_nhdsWithin
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h := hRatio.mul hId
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hx] with x hp
    exact div_mul_cancel₀ _ hp.ne'
  have hsmall : ∀ᶠ x in 𝓝[>] 0, H x<1 := hH.eventually (Iio_mem_nhds zero_lt_one)
  have hPosAndLe : ∀ᶠ x:ℝ in 𝓝[>] 0, 0<C ∧
      C*(geometryQuadraticRadialDefect (L x)/(H x)^A) ≤
      (pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
        pairObservableCovariance β (shiftedBallObservable a s) (shiftedBallObservable b t))/(H x)^A := by
    filter_upwards [hGeo,hsmall] with x hg hh
    rcases hg with ⟨hK,hcv,hbound,hv,hc,hp⟩
    have hne : (L x).Nonempty := by
      by_contra! hEmpty
      rw [hEmpty,measure_empty] at hv
      exact (measure_closedBall_pos (volume:Measure E) 0 zero_lt_one).ne' hv.symm
    have hcomp := isCompact_of_isClosed_isBounded hK hbound
    obtain ⟨hIn,_,_⟩ := compact_convex_hausdorff_annulus_dichotomy (L x) hcomp hcv hne hp
    have h0 : 0∈L x := hIn (mem_closedBall_self (by linarith))
    have hstar := hcv.starConvex h0
    obtain ⟨_,hC,hI⟩ := actualShiftedUnitGlobalDeficit (L x) hK h0 hstar hbound hd hv hc ha hb hs0 hs1 ht0 ht1
    change 0<C at hC
    refine ⟨hC,?_⟩
    have hl := div_le_div_of_nonneg_right hI (Real.rpow_nonneg hp.le A)
    simpa only [mul_div_assoc,geometryQuadraticRadialDefect,C,β,H,unitBallProb,normalizedVolume] using hl
  have hC : 0<C := (hPosAndLe.mono fun _ hh=>hh.1).exists.choose_spec
  have hGD := (tendsto_const_nhds (x:=C)).mul hMoment
  have hLe := le_of_tendsto_of_tendsto hGD hCov
    (hPosAndLe.mono fun _ h=>h.2)
  have hD := actualOutwardCoefficient_pos e hd
  have hCk : C ≤ shiftedMixedLocalFactor e a b s t :=
    (mul_le_mul_iff_right₀ hD).mp (by simpa only [mul_comm] using hLe)
  exact hC.trans_le hCk

#print axioms actualShiftedBoundaryFactor_pos
end
end PowerDistance
