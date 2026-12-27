/- SPDX-License-Identifier: MIT -/
import ActualBallScaleCovariance
import ClosedStarPowerRadiusLaw
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace PowerDistance
open MeasureTheory Metric Set Real Filter
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Cross moment with actual radial ball potential. -/
theorem pairObservableCross_radial
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f P : ℝ → ℝ) (hactual : ∀ x:E, (∫ y:E, f (dist x y) ∂β)=P ‖x‖)
    (hI : Integrable (fun z:E×E => f (dist z.1 z.2)) (α.prod β)) :
    Integrable (fun x:E => P ‖x‖) α ∧
      pairObservableCross α β f = ∫ x:E, P ‖x‖ ∂α := by
  refine ⟨hI.integral_prod_left.congr (ae_of_all _ hactual),?_⟩
  rw [pairObservableCross,integral_prod _ hI]
  exact integral_congr_ae (ae_of_all _ hactual)

/-- Actual low cross moment from a concave ball potential in squared radius. -/
theorem pairObservableCross_radius_law_le
    (α : Measure E) [IsProbabilityMeasure α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s:ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s:ℝ => s) ν)
    (f P : ℝ→ℝ) (hP : Continuous P)
    (hC : ConcaveOn ℝ (Ici 0) (fun s=>P (√s)))
    (hactual : ∀ x:E, (∫ y:E, f (dist x y) ∂(powerDilationBallProb (√(∫ s,s ∂ν))))=P ‖x‖)
    (hI : Integrable (fun z:E×E => f (dist z.1 z.2))
      (α.prod (powerDilationBallProb (√(∫ s,s ∂ν)))))
    (hJ : Integrable (fun z:E×E => f (dist z.1 z.2))
      ((powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E).prod (powerDilationBallProb (√(∫ s,s ∂ν))))) :
    pairObservableCross α (powerDilationBallProb (√(∫ s,s ∂ν))) f ≤
      pairObservableMoment (powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E) f := by
  let β : Measure E := powerDilationBallProb (√(∫ s,s ∂ν))
  let _ : IsProbabilityMeasure β := powerDilationBallProb_isProbabilityMeasure _
  obtain ⟨hA,hC'⟩ := pairObservableCross_radial α β f P hactual hI
  obtain ⟨hB,hD⟩ := pairObservableCross_radial β β f P hactual hJ
  change pairObservableCross α β f ≤ pairObservableMoment β f
  change pairObservableMoment β f = _ at hD
  rw [hC',hD]
  exact RadialPotentialComparison.cross_test_le_dilation α β _ ν hLaw hs hsI P hP hC hA hB rfl

/-- Actual upper cross moment from convex ball potential. -/
theorem pairObservableCross_radius_law_ge
    (α : Measure E) [IsProbabilityMeasure α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hLaw : RadiusLawFubini.RadiusLaw α (powerUnitBallProb : Measure E) ν)
    (hs : Filter.Eventually (fun s:ℝ => 0 ≤ s) (ae ν)) (hsI : Integrable (fun s:ℝ => s) ν)
    (f P : ℝ→ℝ) (hP : Continuous P)
    (hC : ConvexOn ℝ (Ici 0) (fun s=>P (√s)))
    (hactual : ∀ x:E, (∫ y:E, f (dist x y) ∂(powerDilationBallProb (√(∫ s,s ∂ν))))=P ‖x‖)
    (hI : Integrable (fun z:E×E => f (dist z.1 z.2))
      (α.prod (powerDilationBallProb (√(∫ s,s ∂ν)))))
    (hJ : Integrable (fun z:E×E => f (dist z.1 z.2))
      ((powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E).prod (powerDilationBallProb (√(∫ s,s ∂ν))))) :
    pairObservableMoment (powerDilationBallProb (√(∫ s,s ∂ν)) : Measure E) f ≤
      pairObservableCross α (powerDilationBallProb (√(∫ s,s ∂ν))) f := by
  have h := pairObservableCross_radius_law_le α ν hLaw hs hsI (fun r=>-f r) (fun r=>-P r)
    hP.neg hC.neg (fun x=>by simp only [integral_neg,hactual]) hI.neg hJ.neg
  simpa only [pairObservableCross,pairObservableMoment,integral_neg,neg_le_neg_iff] using h

#print axioms pairObservableCross_radial
#print axioms pairObservableCross_radius_law_le
#print axioms pairObservableCross_radius_law_ge
end PowerDistance
