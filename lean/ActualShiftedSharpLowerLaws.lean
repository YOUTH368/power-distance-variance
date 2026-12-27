/- SPDX-License-Identifier: MIT -/
import ActualShiftedBoundaryPositive
set_option warningAsError true
namespace PowerDistance
noncomputable section
open MeasureTheory Metric Set Filter Real ConvexDistancePolar SharpMomentGeometry OutwardTopGraph
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual sharp local Hausdorff lower law for each pair of permitted shifted
distance transforms, with the positive boundary coefficient proved. Matching
actual convex witnesses are supplied by actualShiftedHausdorffWitness. -/
theorem actualShiftedHausdorffLower_unconditional
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixedLocalFactor e a b s t*outwardSharpMomentCoefficient e-ε ≤
      (pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) :=
  actualShiftedHausdorffLower e he hd ha hb hs0 hs1 ht0 ht1
    (actualShiftedBoundaryFactor_pos e he hd ha hb hs0 hs1 ht0 ht1) hε

theorem actualShiftedSymmetricHausdorffLower_unconditional
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K → (volume:Measure E) K=volume (closedBall (0:E) 1) →
      (∫ x:E,x ∂normalizedVolume K)=0 → originSymmetric K →
      hausdorffDist K (closedBall (0:E) 1)=h →
      shiftedMixedLocalFactor e a b s t*(2*outwardSharpMomentCoefficient e)-ε ≤
      (pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) :=
  actualShiftedSymmetricHausdorffLower e he hd ha hb hs0 hs1 ht0 ht1
    (actualShiftedBoundaryFactor_pos e he hd ha hb hs0 hs1 ht0 ht1) hε

theorem actualShiftedRelativeVolumeLower_unconditional
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b s t:ℝ} (ha:0≤a) (hb:0≤b)
    (hs0 : 1 / 2 ≤ s) (hs1:s≤1) (ht0 : 1 / 2 ≤ t) (ht1:t≤1)
    {ε:ℝ} (hε:0<ε) :
    ∃ h>0, ∀ (K:Set E) (_hK:IsClosed K) (_h0:0∈K) (_hstar:StarConvex ℝ 0 K)
      (_hv:(volume:Measure E) K=volume (closedBall (0:E) 1))
      (_hIn:closedBall (0:E) (1-h)⊆K) (_hOut:K⊆closedBall (0:E) (1+h))
      (_hc:(∫ x:E,x ∂normalizedVolume K)=0),
      (4*shiftedMixedLocalFactor e a b s t/(Module.finrank ℝ E:ℝ)-ε)*
        ((volume:Measure E).real (K\closedBall (0:E) 1)/
          (volume:Measure E).real (closedBall (0:E) 1))^2 ≤
      pairObservableCovariance (normalizedVolume K) (shiftedBallObservable a s) (shiftedBallObservable b t)-
      pairObservableCovariance (unitBallProb:Measure E) (shiftedBallObservable a s) (shiftedBallObservable b t) :=
  actualShiftedRelativeVolumeLower e he hd ha hb hs0 hs1 ht0 ht1
    (actualShiftedBoundaryFactor_pos e he hd ha hb hs0 hs1 ht0 ht1) hε

#print axioms actualShiftedHausdorffLower_unconditional
#print axioms actualShiftedSymmetricHausdorffLower_unconditional
#print axioms actualShiftedRelativeVolumeLower_unconditional
end
end PowerDistance
