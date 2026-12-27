/- SPDX-License-Identifier: MIT -/
import ActualShiftedGeometryWitness
import ActualShiftedMixtureGeometryWitness
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The single ordinary convex Hausdorff witness family is chosen before
*every* individual pair of shifts and exponents and every positive finite
compact-parameter mixture. The family is purely geometric. -/
theorem exists_commonShiftedHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (outwardSharpMomentCoefficient e)) ∧
      (∀ (a b s t : ℝ), 0 ≤ a → 0 ≤ b → (1 / 2 : ℝ) ≤ s → s ≤ 1 → (1 / 2 : ℝ) ≤ t → t ≤ 1 →
        Tendsto (fun x=>(pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
          pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
          (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
          (𝓝 (shiftedMixedLocalFactor e a b s t*outwardSharpMomentCoefficient e))) ∧
      (∀ (R:ℝ),0≤R → ∀ (lam:Measure (ShiftParams R)) [IsFiniteMeasure lam],
        Tendsto (fun x=>shiftedMixtureVarianceDeficit (L x) lam/
          (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
          (𝓝 (shiftedMixtureLocalFactor e lam*outwardSharpMomentCoefficient e))) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · intro a b s t ha hb hs0 hs1 ht0 ht1
    exact actualShiftedHausdorffWitness_transfer e he hd ha hb hs0 hs1 ht0 ht1 L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ
  · intro R hR lam _
    exact actualShiftedMixtureHausdorffWitness_transfer e he hd hR lam L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

/-- The single centrally symmetric Hausdorff witness family realizes the
doubled geometric coefficient simultaneously for all admissible pair
covariances and compact positive parameter mixtures. -/
theorem exists_commonShiftedSymmetricHausdorffWitness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    ∃ L:ℝ→Set E, (∀ᶠ x:ℝ in 𝓝[>] 0, IsClosed (L x) ∧ Convex ℝ (L x) ∧
      Bornology.IsBounded (L x) ∧ (volume:Measure E) (L x)=volume (closedBall (0:E) 1) ∧
      (∫ z:E,z ∂normalizedVolume (L x))=0 ∧ 0<hausdorffDist (L x) (closedBall (0:E) 1) ∧ originSymmetric (L x)) ∧
      Tendsto (fun x=>hausdorffDist (L x) (closedBall (0:E) 1)/x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x=>geometryQuadraticRadialDefect (L x)/(hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0) (𝓝 (2*outwardSharpMomentCoefficient e)) ∧
      (∀ (a b s t : ℝ), 0 ≤ a → 0 ≤ b → (1 / 2 : ℝ) ≤ s → s ≤ 1 → (1 / 2 : ℝ) ≤ t → t ≤ 1 →
        Tendsto (fun x=>(pairObservableCovariance (normalizedVolume (L x)) (shiftedBallObservable a s) (shiftedBallObservable b t)-
          pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
          (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
          (𝓝 (shiftedMixedLocalFactor e a b s t*(2*outwardSharpMomentCoefficient e)))) ∧
      (∀ (R:ℝ),0≤R → ∀ (lam:Measure (ShiftParams R)) [IsFiniteMeasure lam],
        Tendsto (fun x=>shiftedMixtureVarianceDeficit (L x) lam/
          (hausdorffDist (L x) (closedBall (0:E) 1))^(((Module.finrank ℝ E:ℝ)+3)/2)) (𝓝[>] 0)
          (𝓝 (shiftedMixtureLocalFactor e lam*(2*outwardSharpMomentCoefficient e)))) := by
  obtain ⟨L,_,_,hGeo,hRatio,hMoment,hδ,_⟩ := sharp_geometry_symmetric_quadratic_mismatch_witness e he hd
  refine ⟨L,?_,hRatio,hMoment,?_,?_⟩
  · exact hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · intro a b s t ha hb hs0 hs1 ht0 ht1
    exact actualShiftedHausdorffWitness_transfer e he hd ha hb hs0 hs1 ht0 ht1 L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ
  · intro R hR lam _
    exact actualShiftedMixtureHausdorffWitness_transfer e he hd hR lam L
      (hGeo.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hRatio hMoment hδ

#print axioms exists_commonShiftedHausdorffWitness
#print axioms exists_commonShiftedSymmetricHausdorffWitness
end
end PowerDistance
