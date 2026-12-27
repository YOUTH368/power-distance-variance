/- SPDX-License-Identifier: MIT -/
import ActualShiftedMixtureWitnessTransfer
import ActualShiftedMixtureLowerLaws
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Complete concrete Hausdorff sharp covariance (mixture variance) upper
witness construction. Geometry is the calibrated normalized outward tip,
or the two antipodal tips in the symmetric case. -/
theorem actualShiftedMixtureHausdorffWitness_transfer
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {Lmax:ℝ} (hL:0≤Lmax) (lam:Measure (ShiftParams Lmax)) [IsFiniteMeasure lam]
    (L:ℝ→Set E) {c:ℝ}
    (hGeo : ∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      0<hausdorffDist (L x) (closedBall (0:E) 1))
    (hRatio : Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1))
    (hMoment : Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 c))
    (hδ : Tendsto (fun x=>geometryMismatch (L x)^2/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x=>(shiftedMixtureVarianceDeficit (L x) lam)/
      (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
      (𝓝 (shiftedMixtureLocalFactor e lam*c)) := by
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
  exact actualShiftedMixture_sharpWitness_transfer e he hd hL lam
    L H (fun x=>(H x)^A) hH hW hGeom hMoment hδ

/-- A genuine equal-volume centered convex witness realizing the actual
transformed pair covariance Hausdorff coefficient. -/
theorem actualShiftedMixtureHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {Lmax:ℝ} (hL:0≤Lmax) (lam:Measure (ShiftParams Lmax)) [IsFiniteMeasure lam] :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (outwardSharpMomentCoefficient e)) ∧
      Tendsto (fun x=>(shiftedMixtureVarianceDeficit (L x) lam)/
        (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
        (𝓝 (shiftedMixtureLocalFactor e lam*outwardSharpMomentCoefficient e)) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · exact actualShiftedMixtureHausdorffWitness_transfer e he hd hL lam L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

theorem actualShiftedMixtureSymmetricHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {Lmax:ℝ} (hL:0≤Lmax) (lam:Measure (ShiftParams Lmax)) [IsFiniteMeasure lam] :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1) ∧ originSymmetric (L x)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (2*outwardSharpMomentCoefficient e)) ∧
      Tendsto (fun x=>(shiftedMixtureVarianceDeficit (L x) lam)/
        (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
        (𝓝 (shiftedMixtureLocalFactor e lam*(2*outwardSharpMomentCoefficient e))) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_symmetric_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · exact actualShiftedMixtureHausdorffWitness_transfer e he hd hL lam L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

#print axioms actualShiftedMixtureHausdorffWitness_transfer
#print axioms actualShiftedMixtureHausdorffWitness
#print axioms actualShiftedMixtureSymmetricHausdorffWitness
end
end PowerDistance
