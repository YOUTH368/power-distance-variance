/- SPDX-License-Identifier: MIT -/
import R78SharpGeometryMismatchWitness
import ActualShiftedHausdorffLower
-- The analytic quotient bridge is supplied by the independent transfer module.
import ActualSharpWitnessTransfer
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual positive geometric coefficient in the cone comparison. The short
positivity proof is extracted from the historical radial-cost theorem. -/
theorem actualOutwardCoefficient_pos (e:E) (hd:2≤Module.finrank ℝ E) :
    0<outwardSharpMomentCoefficient e := by
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hW : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hV : 0<(volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hR : 0<calibratedRadius d := by unfold calibratedRadius; positivity
  unfold outwardSharpMomentCoefficient outwardVolumeRatio
  change 0<((volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1)/(volume:Measure E).real (closedBall 0 1))*
    (8*(calibratedRadius d)^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))
  positivity

/-- Exact conversion from Hausdorff-distance witness data to the actual
covariance quotient, using the analytic expansion and vanishing mismatch. -/
theorem actualShiftedHausdorffWitness_transfer
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    (L:ℝ→Set E) {c:ℝ}
    (hGeo : ∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      0<hausdorffDist (L x) (closedBall (0:E) 1))
    (hRatio : Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1))
    (hMoment : Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 c))
    (hδ : Tendsto (fun x=>geometryMismatch (L x)^2/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x=>(pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
      (𝓝 (shiftedMixedLocalFactor e a b s t*c)) := by
  let H := fun x=>hausdorffDist (L x) (closedBall (0:E) 1)
  let A : ℝ := ((Module.finrank ℝ E:ℝ)+3)/2
  have hx : ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),0<x := self_mem_nhdsWithin
  have hId : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h := hRatio.mul hId
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hx] with x hp
    exact div_mul_cancel₀ _ hp.ne'
  have hGeom : ∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧
      (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      closedBall (0:E) (1-H x)⊆L x ∧ L x⊆closedBall (0:E) (1+H x) := by
    filter_upwards [hGeo] with x hg
    rcases hg with ⟨hK,hcv,hbound,hv,hp⟩
    have hne : (L x).Nonempty := by
      by_contra! hEmpty
      rw [hEmpty,measure_empty] at hv
      exact (measure_closedBall_pos (volume:Measure E) 0 zero_lt_one).ne' hv.symm
    have hcomp := isCompact_of_isClosed_isBounded hK hbound
    obtain ⟨hIn,hOut,_⟩ := compact_convex_hausdorff_annulus_dichotomy (L x) hcomp hcv hne hp
    exact ⟨hK,hv,hIn,hOut⟩
  have hW : ∀ᶠ x:ℝ in 𝓝[>] 0, 0<(H x)^A := by
    filter_upwards [hGeo] with x hx
    exact Real.rpow_pos_of_pos hx.2.2.2.2 _
  exact actualShifted_covariance_sharpWitness_transfer e he hd ha hb hs0 hs1 ht0 ht1
    L H (fun x=>(H x)^A) hH hW hGeom hMoment hδ

/-- A genuine equal-volume centered convex witness realizing the actual
transformed pair covariance Hausdorff coefficient. -/
theorem actualShiftedHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1) :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (outwardSharpMomentCoefficient e)) ∧
      Tendsto (fun x=>(pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
        pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
        (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
        (𝓝 (shiftedMixedLocalFactor e a b s t*outwardSharpMomentCoefficient e)) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · exact actualShiftedHausdorffWitness_transfer e he hd ha hb hs0 hs1 ht0 ht1 L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

theorem actualShiftedSymmetricHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1) :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1) ∧ originSymmetric (L x)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (2*outwardSharpMomentCoefficient e)) ∧
      Tendsto (fun x=>(pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
        pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
        (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
        (𝓝 (shiftedMixedLocalFactor e a b s t*(2*outwardSharpMomentCoefficient e))) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_symmetric_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · exact actualShiftedHausdorffWitness_transfer e he hd ha hb hs0 hs1 ht0 ht1 L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

#print axioms actualOutwardCoefficient_pos
#print axioms actualShiftedHausdorffWitness_transfer
#print axioms actualShiftedHausdorffWitness
#print axioms actualShiftedSymmetricHausdorffWitness
end
end PowerDistance
